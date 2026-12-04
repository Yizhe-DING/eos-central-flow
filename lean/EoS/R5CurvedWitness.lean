module

public import EoS.R5FlatStatement
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue

public section
noncomputable section

namespace EoS.R5.Flat.Witness
open Set Filter
open scoped Topology

private abbrev coord {d : ℕ} (i : Fin d) : Vec d →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i

@[local simp] private theorem coord_apply {d : ℕ} (i : Fin d) (v : Vec d) : coord i v = v i := rfl

private theorem coordF {d : ℕ} (z : Vec d) (i : Fin d) :
    HasFDerivAt (fun x : Vec d => x i) (coord i) z := (coord i).hasFDerivAt

private theorem factor_pos (v : ℝ) : 0 < factor v := by
  unfold factor; nlinarith [sq_nonneg (v+1/2)]

private def residual (z : Vec 3) : ℝ := z 2-(z 0)^2/2

private theorem factorF {d : ℕ} (z : Vec d) (i : Fin d) :
    HasFDerivAt (fun x : Vec d => factor (x i)) ((1+2*z i) • coord i) z := by
  have du := coordF z i
  convert ((du.const_add 2).add (du.mul du)) using 1
  · funext x; simp [factor,pow_two]
  · ext v; simp; ring

private theorem resF (z : Vec 3) :
    HasFDerivAt residual (coord 2 - (z 0) • coord 0) z := by
  have du := coordF z 0
  convert (coordF z 2).sub ((du.mul du).mul_const (1/2 : ℝ)) using 1
  · funext w; simp [residual,pow_two,div_eq_mul_inv]
  · ext v; simp; ring

private theorem derivG (z w : Vec 3) :
    fderiv ℝ curvedG z w = (1+2*z 1)*w 1*(residual z)^2/2
      + factor (z 1)*residual z*(w 2-z 0*w 0) := by
  have dr := resF z
  have hd := ((factorF z 1).mul (dr.mul dr)).mul_const (1/2 : ℝ)
  have actual := hd.congr_of_eventuallyEq (f₁ := curvedG) (Filter.Eventually.of_forall (fun p => by
    simp [curvedG,residual,pow_two,div_eq_mul_inv]))
  rw [actual.fderiv]
  simp; ring

private theorem gradG (z : Vec 3) :
    grad curvedG z = vec3 (-factor (z 1)*residual z*z 0)
      ((1+2*z 1)*(residual z)^2/2) (factor (z 1)*residual z) := by
  ext i
  change fderiv ℝ curvedG z (EuclideanSpace.single i 1) = _
  rw [derivG]
  fin_cases i <;> norm_num [vec3,EuclideanSpace.single,PiLp.single_apply]

private theorem res_embed (y : Vec 2) : residual (embed y) = 0 := by
  simp [residual,embed,vec3]

private theorem grad_embed (y : Vec 2) : grad curvedG (embed y) = 0 := by
  rw [gradG,res_embed]
  ext i; fin_cases i <;> simp [vec3]

private theorem gradGSmooth (z : Vec 3) : DifferentiableAt ℝ (grad curvedG) z := by
  rw [differentiableAt_piLp]
  intro i
  have cx := (coordF z 0).differentiableAt
  have cy := (coordF z 1).differentiableAt
  have cr := (resF z).differentiableAt
  have cf := (factorF z 1).differentiableAt
  simp_rw [gradG]
  fin_cases i <;> dsimp [vec3] <;> fun_prop

private theorem hess_embed (y : Vec 2) (w : Vec 3) :
    fderiv ℝ (grad curvedG) (embed y) w = (factor (y 1)*inner ℝ (conormal y) w) • conormal y := by
  let z := embed y
  have dr := resF z
  have cf := factorF z 1
  have cy := coordF z 1
  have cx := coordF z 0
  have c0 := ((cf.neg.mul dr).mul cx)
  have c1 := ((((cy.const_mul 2).const_add 1).mul (dr.mul dr)).mul_const (1/2 : ℝ))
  have c2 := cf.mul dr
  have dp (i : Fin 3) := (coord i).hasFDerivAt.comp z (gradGSmooth z).hasFDerivAt
  have inn : inner ℝ (conormal y) w = w 2 - y 0*w 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [conormal,vec3,dotProduct,Fin.sum_univ_succ]; ring
  rw [inn]
  ext i
  change (coord i) (fderiv ℝ (grad curvedG) z w) = _
  have aux {i : Fin 3} {f : Vec 3 → ℝ} {D : Vec 3 →L[ℝ] ℝ}
      (eq : (coord i) ∘ grad curvedG = f) (hd : HasFDerivAt f D z) :
      (coord i) (fderiv ℝ (grad curvedG) z w) = D w := by
    have hh := dp i
    rw [eq] at hh
    exact congrArg (fun l : Vec 3 →L[ℝ] ℝ => l w) (hh.unique hd)
  have hz : residual z = 0 := res_embed _
  fin_cases i
  · apply (aux (i:=0) (by funext v; change (grad curvedG v) 0 = _; rw [gradG]; rfl) c0).trans
    simp [z,embed,vec3,conormal,residual]; ring
  · apply (aux (i:=1) (by funext v; change (grad curvedG v) 1 = _; rw [gradG]; dsimp [vec3]; ring) c1).trans
    simp [z,embed,vec3,conormal,residual]
  · apply (aux (i:=2) (by funext v; change (grad curvedG v) 2 = _; rw [gradG]; rfl) c2).trans
    simp [z,embed,vec3,conormal,residual]


private def metricU (y : Vec 2) := 1+(y 0)^2
private def sx (y : Vec 2) := 2*y 0*factor (y 1)
private def sy (y : Vec 2) := (1+2*y 1)*metricU y

private theorem metric_pos (y : Vec 2) : 0 < metricU y := by unfold metricU; positivity

private theorem sharpF (y : Vec 2) : HasFDerivAt curvedS (sx y • coord 0 + sy y • coord 1) y := by
  have du := coordF y 0
  convert (factorF y 1).mul ((du.mul du).const_add 1) using 1
  · funext p; simp [curvedS,pow_two]
  · ext v; simp [sx,sy,metricU]; ring

private theorem grad_s (y : Vec 2) : grad curvedS y = vec2 (sx y) (sy y) := by
  ext i; change fderiv ℝ curvedS y (EuclideanSpace.single i 1) = _
  rw [(sharpF y).fderiv]
  fin_cases i <;> simp [vec2,EuclideanSpace.single]

private theorem grad_h (y : Vec 2) : grad (curvedH ∘ embed) y = vec2 (-1) (-1) := by
  have dh := (coordF y 0).neg.sub (coordF y 1)
  have hd := dh.congr_of_eventuallyEq (f₁ := curvedH ∘ embed) (Filter.Eventually.of_forall (fun _ => rfl))
  ext i; change fderiv ℝ (curvedH ∘ embed) y (EuclideanSpace.single i 1) = _
  rw [hd.fderiv]
  fin_cases i <;> simp [vec2,EuclideanSpace.single]

private def den (y : Vec 2) := (sx y)^2 / metricU y + (sy y)^2
private def num (y : Vec 2) := sx y/metricU y + sy y

private theorem induced_s (y : Vec 2) : inducedGrad curvedS y = vec2 (sx y/metricU y) (sy y) := by
  rw [inducedGrad,grad_s]; rfl

private theorem induced_h (y : Vec 2) : inducedGrad (curvedH ∘ embed) y = vec2 (-1/metricU y) (-1) := by
  rw [inducedGrad,grad_h]; rfl

private theorem sigma_chart (y : Vec 2) : curvedSigma y = 2*num y / den y := by
  unfold curvedSigma
  rw [induced_s,induced_h]
  have mu := (metric_pos y).ne'
  change -2*(metricU y*(sx y/metricU y)*(-1/metricU y)+sy y*(-1)) /
      (metricU y*(sx y/metricU y)*(sx y/metricU y)+sy y*sy y) = _
  congr 1
  · unfold num; field_simp [mu]; ring
  · unfold den; field_simp [mu]

private theorem field_chart (y : Vec 2) : curvedF y =
    vec2 (1/metricU y-(curvedSigma y/2)*(sx y/metricU y))
      (1-(curvedSigma y/2)*sy y) := by
  unfold curvedF
  rw [induced_s,induced_h]
  ext i; fin_cases i <;> simp [vec2,neg_div]

private theorem den_zero : den 0 = 1 := by norm_num [den,sx,sy,metricU]
private theorem sigma_zero : curvedSigma 0 = 2 := by norm_num [sigma_chart,num,den_zero,sx,sy,metricU]
private theorem field_zero : curvedF 0 = vec2 1 0 := by
  rw [field_chart,sigma_zero]; norm_num [sx,sy,metricU]

private theorem first_integral (y : Vec 2) (hd : den y ≠ 0) : fderiv ℝ curvedS y (curvedF y) = 0 := by
  rw [(sharpF y).fderiv,field_chart,sigma_chart]
  change sx y*(1/metricU y-(2*num y/den y/2)*(sx y/metricU y)) +
    sy y*(1-(2*num y/den y/2)*sy y)=0
  calc _ = num y - (num y / den y)*den y := by unfold num den; ring
       _ = 0 := by field_simp [hd]; ring

private theorem sigma_smooth : ContDiffAt ℝ 1 curvedSigma 0 := by
  rw [show curvedSigma = fun y => 2*num y / den y from funext sigma_chart]
  have hx : ContDiffAt ℝ 1 (fun y : Vec 2 => y 0) 0 := (coord 0).contDiff.contDiffAt
  have hy : ContDiffAt ℝ 1 (fun y : Vec 2 => y 1) 0 := (coord 1).contDiff.contDiffAt
  have hm : ContDiffAt ℝ 1 metricU 0 := by unfold metricU; fun_prop
  have hpos := (metric_pos (0:Vec 2)).ne'
  have hs : ContDiffAt ℝ 1 sx 0 := by unfold sx factor; fun_prop
  have ht : ContDiffAt ℝ 1 sy 0 := by unfold sy; fun_prop
  have hn : ContDiffAt ℝ 1 num 0 := by unfold num; fun_prop
  have hd : ContDiffAt ℝ 1 den 0 := by unfold den; fun_prop
  exact (contDiffAt_const.mul hn).div hd (by rw [den_zero]; norm_num)

private theorem field_smooth : ContDiffAt ℝ 1 curvedF 0 := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  have hx : ContDiffAt ℝ 1 (fun y : Vec 2 => y 0) 0 := (coord 0).contDiff.contDiffAt
  have hy : ContDiffAt ℝ 1 (fun y : Vec 2 => y 1) 0 := (coord 1).contDiff.contDiffAt
  have hm : ContDiffAt ℝ 1 metricU 0 := by unfold metricU; fun_prop
  have hpos := (metric_pos (0:Vec 2)).ne'
  have hs : ContDiffAt ℝ 1 sx 0 := by unfold sx factor; fun_prop
  have ht : ContDiffAt ℝ 1 sy 0 := by unfold sy; fun_prop
  have hc := sigma_smooth
  simp_rw [field_chart]
  fin_cases i <;> dsimp [vec2] <;> fun_prop


private theorem flow_arc :
    ∃ (T : ℝ) (Y : ℝ → Vec 2), 0 < T ∧ Y 0 = 0 ∧
      ∀ t ∈ Icc 0 T, curvedS (Y t) = 2 ∧ 0 < curvedSigma (Y t) ∧
        HasDerivWithinAt Y (curvedF (Y t)) (Icc 0 T) t := by
  obtain ⟨Y,hY,r,hr,ode⟩ :=
    field_smooth.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have int : Ioo (0-r) (0+r) ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hc : ContinuousAt (fun t => curvedSigma (Y t)) 0 := by
    have d := (ode 0 (show (0:ℝ) ∈ Ioo (0-r) (0+r) from ⟨by linarith, by linarith⟩)).continuousAt
    change ContinuousAt (curvedSigma ∘ Y) 0
    have cc : ContinuousAt curvedSigma (Y 0) := by rw [hY]; exact sigma_smooth.continuousAt
    exact cc.comp d
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), 0 < curvedSigma (Y t) :=
    hc.tendsto.eventually (eventually_gt_nhds (by simp [hY,sigma_zero]))
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem int hp)
  let B := Metric.ball (0:ℝ) e
  have domain {t : ℝ} (ht : t ∈ B) :
      t ∈ Ioo (0-r) (0+r) ∧ 0 < curvedSigma (Y t) := hball ht
  have hder {t : ℝ} (ht : t ∈ B) : HasDerivAt (curvedS ∘ Y) 0 t := by
    obtain ⟨hit,hp⟩ := domain ht
    have nd : den (Y t) ≠ 0 := by
      intro hz; rw [sigma_chart,hz,div_zero] at hp; exact (lt_irrefl _ hp)
    have h := (sharpF (Y t)).comp_hasDerivAt t (ode t hit)
    have v := first_integral (Y t) nd
    rw [(sharpF (Y t)).fderiv] at v
    rwa [v] at h
  have hb : (0:ℝ) ∈ B := Metric.mem_ball_self he
  have const_on {t : ℝ} (ht : t ∈ B) : curvedS (Y t) = 2 := by
    have Q := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (s := B) (f := curvedS ∘ Y) (convex_ball (0:ℝ) e).isPreconnected
      (fun z hz => (hder hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hder hz).deriv) ht hb
    simpa [Function.comp_def,hY,curvedS,factor] using Q
  refine ⟨e/2,Y,by positivity,hY,?_⟩
  intro t ht
  have hit : t ∈ B := by
    change dist t 0 < e
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    linarith [ht.2]
  exact ⟨const_on hit,(domain hit).2,(ode t (domain hit).1).hasDerivWithinAt⟩

theorem curved_witness : CurvedWitnessStatement := by
  refine ⟨?_,?_,by norm_num [curvedS,factor],?_,sigma_zero,field_zero,flow_arc⟩
  · intro z
    have fp := factor_pos (z 1)
    refine ⟨div_nonneg (mul_nonneg fp.le (sq_nonneg _)) (by norm_num),?_⟩
    constructor
    · intro hz
      have hr : z 2-(z 0)^2/2=0 := by
        have hprod : factor (z 1)*(z 2-(z 0)^2/2)^2=0 := by
          unfold curvedG at hz; linarith only [hz]
        simpa [fp.ne'] using hprod
      ext i
      fin_cases i <;> simp [embed,vec2,vec3]; linarith only [hr]
    · intro hz
      have e := congrArg (fun x : Vec 3 => x 2) hz
      simp only [embed,vec2,vec3] at e
      change z 2 = (z 0)^2/2 at e
      simp [curvedG,e]
  · intro y
    refine ⟨grad_embed y,?_,hess_embed y⟩
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [conormal,vec3,curvedS,Fin.sum_univ_succ]; ring
  · rw [induced_s]
    norm_num [sx,sy,metricU]

example : type_of% curved_witness = CurvedWitnessStatement := rfl
#print axioms curved_witness

end EoS.R5.Flat.Witness

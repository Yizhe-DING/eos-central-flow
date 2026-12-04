module

public import EoS.R4Scaled

@[expose] public section
noncomputable section
namespace EoS.R4
open Set
open scoped ContDiff
open EoS.R3.Action (envF phaseArea physical_differentials positiveCylinder)

theorem dr_line {f : Plane → ℝ} (hf : Differentiable ℝ f) (r z : ℝ) :
    HasDerivAt (fun v => f (v,z)) (pr f (r,z)) r := by
  convert (hf (r,z)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id r).prodMk (hasDerivAt_const r z)) using 1 <;> rfl

theorem dz_line {f : Plane → ℝ} (hf : Differentiable ℝ f) (r z : ℝ) :
    HasDerivAt (fun v => f (r,v)) (pz f (r,z)) z := by
  convert (hf (r,z)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z r).prodMk (hasDerivAt_id z)) using 1 <;> rfl

theorem pr_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pr f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem pz_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pz f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem slope_pr (D : Data) (z : ℝ) : slope D z=pr D.s (0,z) :=
  (dr_line (D.smoothS.differentiable (by simp)) 0 z).deriv
theorem h_pr (D : Data) (z : ℝ) : normalH D z=pr D.h (0,z) :=
  (dr_line (D.smoothH.differentiable (by simp)) 0 z).deriv
theorem speed_pz (D : Data) (z : ℝ) : speed D z= -pz D.h (0,z) :=
  congrArg Neg.neg (dz_line (D.smoothH.differentiable (by simp)) 0 z).deriv
theorem rr_pr {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℝ) :
    rr f z = pr (pr f) (0,z) := by
  unfold rr
  have eqn : deriv (fun v => f (v,z)) = fun r => pr f (r,z) :=
    funext fun r => (dr_line (hf.differentiable (by simp)) r z).deriv
  rw [eqn]
  exact (dr_line ((pr_smooth hf).differentiable (by simp)) 0 z).deriv

theorem slope_pos (D : Data) (z : ℝ) : 0 < slope D z := by
  obtain ⟨a,_,ha,h⟩ := D.slopeBounds; exact ha.trans_le (h z).1

@[fun_prop] theorem slope_smooth (D : Data) : ContDiff ℝ ∞ (slope D) := by
  simp_rw [funext (slope_pr D)]
  exact (pr_smooth D.smoothS).comp (contDiff_const.prodMk contDiff_id)

@[fun_prop] theorem normalH_smooth (D : Data) : ContDiff ℝ ∞ (normalH D) := by
  rw [funext (h_pr D)]
  exact (pr_smooth D.smoothH).comp (contDiff_const.prodMk contDiff_id)

@[fun_prop] theorem speed_smooth (D : Data) : ContDiff ℝ ∞ (speed D) := by
  rw [funext (speed_pz D)]
  exact ((pz_smooth D.smoothH).comp (contDiff_const.prodMk contDiff_id)).neg

@[fun_prop] theorem beta_smooth (D : Data) : ContDiff ℝ ∞ (beta D) :=
  (normalH_smooth D).neg.div (slope_smooth D) (fun z => (slope_pos D z).ne')

@[fun_prop] theorem kappa_smooth (D : Data) : ContDiff ℝ ∞ (kappa D) := by
  have sr := pr_smooth (pr_smooth D.smoothS)
  have hr := pr_smooth (pr_smooth D.smoothH)
  have phi := D.smoothPhi
  have psi := D.smoothPsi
  have da := (contDiff_infty_iff_deriv.mp (slope_smooth D)).2
  unfold kappa; simp_rw [rr_pr D.smoothS,rr_pr D.smoothH]
  fun_prop (disch := intro z; exact (slope_pos D z).ne')

theorem rhs_smooth (D : Data) : ContDiff ℝ ∞ (rhs D) := by unfold rhs; fun_prop

theorem slope_dz (D : Data) (z : ℝ) : deriv (slope D) z=pz (pr D.s) (0,z) := by
  rw [funext (slope_pr D)]
  exact (dz_line ((pr_smooth D.smoothS).differentiable (by simp)) 0 z).deriv

theorem s_pz_zero (D : Data) (z : ℝ) : pz D.s (0,z)=0 := by
  have hh := (dz_line (D.smoothS.differentiable (by simp)) 0 z).deriv
  simp_rw [D.sheet] at hh
  simpa using hh.symm

theorem omega_open (D : Data) : IsOpen (omega D) :=
  (isOpen_lt continuous_const ((beta_smooth D).continuous.comp continuous_fst)).inter
    (isOpen_ne.preimage (continuous_fst.comp continuous_snd))

theorem frozen_smooth (D : Data) : ContDiffOn ℝ ∞ (frozen D) (omega D) := by
  have gf := physical_differentials.1
  let f (p : Phase) : R3.Action.CircleState := (beta D p.1,Real.log p.2.1,p.2.2)
  have h : ContDiffOn ℝ ∞ f (omega D) := by
    have x : ContDiff ℝ ∞ (fun p : Phase => p.2.1) := contDiff_fst.comp contDiff_snd
    have u : ContDiff ℝ ∞ (fun p : Phase => p.2.2) := contDiff_snd.comp contDiff_snd
    have l := x.contDiffOn.log (s:=omega D) (fun (p : Phase) (hp : p ∈ omega D) => hp.2)
    exact (((beta_smooth D).comp contDiff_fst).contDiffOn).prodMk (l.prodMk u.contDiffOn)
  change ContDiffOn ℝ ∞ (fun p : Phase => slope D p.1 * phaseArea (f p)) (omega D)
  exact ((slope_smooth D).comp contDiff_fst).contDiffOn.mul
    (gf.comp h (fun _ hp => hp.1))

theorem scaled_smooth (D : Data) : ContDiff ℝ ∞ (fun w : ℝ × Phase => scaledStep D w.1 w.2) := by
  have S := D.smoothS
  have F := D.smoothPhi
  have P := D.smoothPsi
  have G := D.smoothB
  have S1 := pr_smooth S; have S2 := pz_smooth S
  have H1 := pr_smooth D.smoothH; have H2 := pz_smooth D.smoothH
  have F1 := pr_smooth F; have F2 := pz_smooth F
  have P1 := pr_smooth P; have P2 := pz_smooth P
  have cg := G.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  unfold scaledStep; dsimp only; fun_prop

theorem scaled_zero (D : Data) (p : Phase) : scaledStep D 0 p=(p.1,-p.2.1,p.2.2) := by
  norm_num [scaledStep,D.sheet]
theorem pair_zero (D : Data) (p : Phase) : pairStep D 0 p=p := by simp [pairStep,scaled_zero]

theorem gd_unpack (D : Data) (t : ℝ) (p : Phase) :
    gd D (t^2) (unpack t p) = unpack t (scaledStep D t p) := by
  obtain ⟨z,x,u⟩ := p
  let r := t*u
  let X := t*x
  let y := (r,z)
  have diff {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) := hf.differentiable (by simp)
  have d := D.smoothB.differentiable (by simp)
  have dx := hasDerivAt_id X
  have dxB := (d (X,y)).hasFDerivAt.comp_hasDerivAt X (dx.prodMk (hasDerivAt_const X y))
  have drB := (d (X,y)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r X).prodMk ((hasDerivAt_id r).prodMk (hasDerivAt_const r z)))
  have dzB := (d (X,y)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z X).prodMk ((hasDerivAt_const z r).prodMk (hasDerivAt_id z)))
  have dxL : HasDerivAt (fun v => loss D (t^2) v r z) _ X :=
    (((((((dx.pow 2).const_mul (D.s y)).div_const 2).add ((dx.pow 3).const_mul (D.φ y))).add
      ((dx.pow 4).const_mul (D.ψ y))).add ((dx.pow 5).mul dxB)).add_const (t^2*D.h y))
  have drL : HasDerivAt (fun v => loss D (t^2) X v z) _ r :=
    (((((((dr_line (diff D.smoothS) r z).mul_const (X^2)).div_const 2).add
      ((dr_line (diff D.smoothPhi) r z).mul_const (X^3))).add
      ((dr_line (diff D.smoothPsi) r z).mul_const (X^4))).add (drB.const_mul (X^5))).add
      ((dr_line (diff D.smoothH) r z).const_mul (t^2)))
  have dzL : HasDerivAt (loss D (t^2) X r) _ z :=
    (((((((dz_line (diff D.smoothS) r z).mul_const (X^2)).div_const 2).add
      ((dz_line (diff D.smoothPhi) r z).mul_const (X^3))).add
      ((dz_line (diff D.smoothPsi) r z).mul_const (X^4))).add (dzB.const_mul (X^5))).add
      ((dz_line (diff D.smoothH) r z).const_mul (t^2)))
  unfold gd unpack scaledStep
  dsimp only [Prod.fst,Prod.snd,Sliding.Point.x,Sliding.Point.r,Sliding.Point.z]
  change Sliding.Point.mk (X-deriv (fun v => loss D (t^2) v r z) X)
    (r-deriv (fun v => loss D (t^2) X v z) r) (z-deriv (loss D (t^2) X r) z) = _
  rw [dxL.deriv,drL.deriv,dzL.deriv]
  dsimp [r,X,y]
  simp only [show (0:Plane) = (0,0) from rfl]
  congr 1 <;> ring

end EoS.R4

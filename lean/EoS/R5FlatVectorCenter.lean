module

public import EoS.R5FlatStableStep
public import EoS.R5FlatCenter
public import EoS.R5FlatScalarGraph

/- The all-normal first-order center in Cartesian coordinates, including its
stable component, is selected by the true Euclidean Hessian. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Flat.VectorCenter
open Filter Set
open scoped ContDiff Topology
open Spectrum
variable {m q : ℕ}

private theorem hessian_reg (D : Data m q) : ContDiff ℝ ∞ (hessian D) := by
  let G (p : Pt m q) := fderiv ℝ (fun x => D.g (p.1,x)) p.2
  have smG : ContDiff ℝ ∞ G := by
    apply ContDiff.fderiv (m:=∞) (n:=∞) (f:=fun (p : Pt m q) x => D.g (p.1,x))
      (g:=Prod.snd) _ contDiff_snd (by simp)
    exact D.smoothG.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  have smH : ContDiff ℝ ∞ (fun y : Vec m => fderiv ℝ (fun x => G (y,x)) 0) :=
    smG.fderiv contDiff_const (by simp)
  exact contDiff_const.clm_comp smH

private theorem top_pair (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) (w : Vec (q+1)) :
    inner ℝ (hessian D y w) (D.v y) = D.s y * inner ℝ (D.v y) w := by
  let f := fun x => D.g (y,x)
  have sm : ContDiff ℝ ∞ f := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have sym : inner ℝ (hessian D y w) (D.v y) = inner ℝ (hessian D y (D.v y)) w := by
    rw [hessian_inner,hessian_inner]; exact sm.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  rw [sym,hessian_eq,D.eig y hy,real_inner_smul_left]

theorem normal_invertible (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    (hessian D y).IsInvertible := by
  have inj : Function.Injective (hessian D y) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have pair := top_pair D y hy w
    rw [hw,inner_zero_left] at pair
    have sp : 0 < D.s y := by linarith [D.top_sep y hy,D.gap_le_one]
    have orth := (mul_eq_zero.mp pair.symm).resolve_left sp.ne'
    have low := (D.stable y hy w orth).1
    rw [← hessian_eq,hw,inner_zero_left] at low
    by_contra nw
    exact (not_lt_of_ge low) (mul_pos D.gap_pos (sq_pos_of_pos (norm_pos_iff.mpr nw)))
  exact ⟨(LinearEquiv.ofInjectiveEndo (hessian D y).toLinearMap inj).toContinuousLinearEquiv,rfl⟩

def normalGrad (f : Pt m q → ℝ) (p : Pt m q) := grad (fun x => f (p.1,x)) p.2

private theorem normalGrad_smooth {f : Pt m q → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (normalGrad f) := by
  let G (p : Pt m q) := fderiv ℝ (fun x => f (p.1,x)) p.2
  have h : ContDiff ℝ ∞ G := by
    apply ContDiff.fderiv (m:=∞) (n:=∞) (f:=fun (p : Pt m q) x => f (p.1,x))
      (g:=Prod.snd) _ contDiff_snd (by simp)
    exact hf.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  unfold normalGrad; simp_rw [grad_riesz]
  exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.comp h

def center (D : Data m q) (y : Vec m) := -(hessian D y).inverse (normalGrad D.h (y,0))

theorem center_smooth (D : Data m q) : ContDiffOn ℝ ∞ (center D) D.openSet := by
  intro y hy
  have hi := ((normal_invertible D y hy).contDiffAt_map_inverse (𝕜:=ℝ) (n:=∞)).comp y (hessian_reg D).contDiffAt
  have hg := (normalGrad_smooth D.smoothH).comp ((contDiff_id (𝕜:=ℝ) (E:=Vec m)).prodMk (contDiff_const (c:=(0:Vec (q+1)))))
  exact (hi.clm_apply hg.contDiffAt).neg.contDiffWithinAt

theorem center_equation (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    hessian D y (center D y) = -normalGrad D.h (y,0) := by
  rw [center,map_neg,(normal_invertible D y hy).self_apply_inverse]

theorem center_parts (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    inner ℝ (D.v y) (center D y) = Center.criticalCenter D y ∧
    hessian D y (perp D y (center D y)) = -perp D y (normalGrad D.h (y,0)) := by
  have top := top_pair D y hy (center D y)
  rw [center_equation D y hy,inner_neg_left,real_inner_comm (D.v y) (normalGrad D.h (y,0))] at top
  have sp : 0 < D.s y := by linarith [D.top_sep y hy,D.gap_le_one]
  constructor
  · apply (eq_div_iff sp.ne').mpr
    rw [mul_comm,← top]; rfl
  · rw [perp,map_sub,map_smul,hessian_eq D y (D.v y),D.eig y hy,smul_smul,center_equation D y hy,
      mul_comm,← top,neg_smul]
    unfold perp
    abel

private theorem step_eq (D : Data m q) (t : ℝ) (y : Vec m) (x : Vec (q+1)) :
    (gd D t (y,x)).2 = x - (normalGrad D.g (y,x) + t • normalGrad D.h (y,x)) := by
  have hg : ContDiff ℝ ∞ (fun v => D.g (y,v)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have hh : ContDiff ℝ ∞ (fun v => D.h (y,v)) := D.smoothH.comp (contDiff_const.prodMk contDiff_id)
  change x-grad (fun v => D.g (y,v)+t*D.h (y,v)) x = _
  unfold normalGrad; simp_rw [grad_riesz]
  rw [fderiv_fun_add ((hg.differentiable (by simp)) x) (((hh.differentiable (by simp)) x).const_mul t),
    fderiv_const_mul ((hh.differentiable (by simp)) x),map_add,map_smul]

private theorem grad_deriv (D : Data m q) (y : Vec m) :
    HasFDerivAt (fun x => normalGrad D.g (y,x)) (hessian D y) 0 := by
  have sm : ContDiff ℝ ∞ (fun x => D.g (y,x)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have d := (sm.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).differentiable (by simp) (0 : Vec (q+1))
  have g := (InnerProductSpace.toDual ℝ (Vec (q+1))).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0 d.hasFDerivAt
  simpa [normalGrad,grad_riesz,hessian,Function.comp_def] using g

/-- At the full center, the true GD normal displacement has zero derivative
in the scale parameter in every normal direction simultaneously. -/
theorem center_step_derivative (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    HasDerivAt (fun t : ℝ => (gd D t (y,t • center D y)).2 - t • center D y) 0 0 := by
  let c := center D y
  have ray : HasDerivAt (fun t : ℝ => t • c) c 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const c
  have gr := (by simpa using grad_deriv D y : HasFDerivAt (fun x => normalGrad D.g (y,x)) (hessian D y) ((0:ℝ) • c)).comp_hasDerivAt 0 ray
  have cr : ContDiff ℝ ∞ (fun t : ℝ => (y,t • c)) := contDiff_const.prodMk (contDiff_id.smul contDiff_const)
  have hr := ((normalGrad_smooth D.smoothH).comp cr).differentiable (by simp)
  have hd := (hasDerivAt_id (0:ℝ)).smul (hr 0).hasDerivAt
  simpa [step_eq,Function.comp_def,Pi.sub_def,Pi.add_def,Pi.smul_def,c,center_equation D y hy] using
    (ray.sub (gr.add hd)).sub ray

def updated (D : Data m q) (p : ℝ × Vec m) := gd D p.1 (p.2,p.1 • center D p.2)

def movingDefect (D : Data m q) (p : ℝ × Vec m) :=
  (updated D p).2 - p.1 • center D (updated D p).1

private theorem update_base (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    updated D (0,y) = (y,0) := by simp [updated,ScalarGraph.gd_base D y hy]

private theorem update_reg (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    ContDiffAt ℝ ∞ (updated D) (0,y) := by
  have hc := (center_smooth D y hy).contDiffAt (D.isOpen.mem_nhds hy)
  let loc (p : ℝ × Vec m) : ℝ × Pt m q := (p.1,p.2,p.1 • center D p.2)
  have c : ContDiffAt ℝ ∞ (fun p : ℝ × Vec m => center D p.2) (0,y) := hc.comp (f:=Prod.snd) ((0:ℝ),y) contDiffAt_snd
  have cl : ContDiffAt ℝ ∞ loc (0,y) := contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_fst.smul c))
  exact (ScalarGraph.gd_smooth D).contDiffAt.comp (f:=loc) ((0:ℝ),y) cl

private theorem defect_reg (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    ContDiffAt ℝ ∞ (movingDefect D) (0,y) := by
  have h := update_reg D y hy
  have hc := (center_smooth D y hy).contDiffAt (D.isOpen.mem_nhds hy)
  have hc' : ContDiffAt ℝ ∞ (center D) (updated D (0,y)).1 := by rw [update_base D y hy]; exact hc
  exact h.snd.sub (contDiffAt_fst.smul (hc'.comp (f:=fun p => (updated D p).1) ((0:ℝ),y) h.fst))

private theorem defect_time (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    HasDerivAt (fun t : ℝ => movingDefect D (t,y)) 0 0 := by
  have ctr := center_step_derivative D y hy
  have b := (hasDerivAt_id (0:ℝ)).smul_const (center D y)
  have df : HasDerivAt (fun t : ℝ => (updated D (t,y)).2) (center D y) 0 := by
    simpa [updated,Pi.add_def] using ctr.add b
  have line : ContDiffAt ℝ ∞ (fun t : ℝ => (t,y)) 0 := contDiffAt_id.prodMk contDiffAt_const
  have zreg := (update_reg D y hy).fst.comp 0 line
  have hc := (center_smooth D y hy).contDiffAt (D.isOpen.mem_nhds hy)
  have hg : ContDiffAt ℝ ∞ (center D) (updated D (0,y)).1 := by rw [update_base D y hy]; exact hc
  have reg := hg.comp 0 zreg
  have db := (hasDerivAt_id (0:ℝ)).smul (reg.differentiableAt (by simp)).hasDerivAt
  simpa [movingDefect,Pi.smul_def,Pi.sub_def,Function.comp_def,update_base D y hy] using df.sub db

private theorem quotient_vanish (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    Division.quotient (movingDefect D) (0,y) = 0 := by
  rw [Division.quotient_zero]
  have line := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) y)
  have der : HasDerivAt (fun t : ℝ => movingDefect D (t,y)) (fderiv ℝ (movingDefect D) (0,y) (1,0)) 0 :=
    ((defect_reg D y hy).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ => (t,y)) 0 line
  exact der.unique (defect_time D y hy)

/-- The true normal defect relative to the center at the UPDATED base is a
smooth quadratic remainder on each open germ, for arbitrary stable dimension. -/
theorem center_moving_quadratic (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    ∃ R : ℝ × Vec m → Vec (q+1), ContDiffAt ℝ ∞ R (0,y) ∧
      ∀ᶠ p in 𝓝 ((0:ℝ),y), movingDefect D p = p.1^2 • R p := by
  let F := movingDefect D
  have hf := defect_reg D y hy
  have hq := Division.quotient_smoothAt hf
  refine ⟨Division.quotient (Division.quotient F),Division.quotient_smoothAt hq,?_⟩
  have dom : ∀ᶠ p in 𝓝 ((0:ℝ),y), p.2 ∈ D.openSet :=
    continuousAt_snd (D.isOpen.mem_nhds hy)
  filter_upwards [Division.factor_eventually hf,Division.factor_eventually hq,dom] with p h1 h2 hp
  have f0 : movingDefect D (0,p.2) = 0 := by simp [movingDefect,update_base D p.2 hp]
  rw [f0,sub_zero] at h1
  rw [quotient_vanish D p.2 hp,sub_zero] at h2
  rw [h1,h2,smul_smul,pow_two]

#print axioms normal_invertible
#print axioms center_smooth
#print axioms center_parts
#print axioms center_moving_quadratic

end EoS.R5.Flat.VectorCenter

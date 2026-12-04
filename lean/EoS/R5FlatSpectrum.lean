module
public import EoS.R5FlatStatement
public import EoS.R5FlatHomological
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Spectrum
open scoped ContDiff
variable {d m q : ℕ}

private theorem riesz_grad (f : Vec d → ℝ) (x : Vec d) :
    grad f x = (InnerProductSpace.toDual ℝ (Vec d)).symm (fderiv ℝ f x) := by
  ext i
  have H := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
    (x := EuclideanSpace.single i 1) (y := fderiv ℝ f x)
  rw [EuclideanSpace.inner_single_right] at H
  simpa [grad] using H.symm

def hessian (D : Data m q) (y : Vec m) : Vec (q+1) →L[ℝ] Vec (q+1) :=
  (InnerProductSpace.toDual ℝ (Vec (q+1))).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (fderiv ℝ (fderiv ℝ (fun x => D.g (y,x))) 0)

theorem hessian_inner (D : Data m q) (y : Vec m) (w u : Vec (q+1)) :
    inner ℝ (hessian D y w) u = fderiv ℝ (fderiv ℝ (fun x => D.g (y,x))) 0 w u := by
  apply InnerProductSpace.toDual_symm_apply

private theorem symmetry (D : Data m q) (y : Vec m) (u w : Vec (q+1)) :
    inner ℝ (hessian D y w) u = inner ℝ (hessian D y u) w := by
  let f := fun x => D.g (y,x)
  have sm : ContDiff ℝ ∞ f := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  rw [hessian_inner,hessian_inner]
  exact sm.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem hessian_eq (D : Data m q) (y : Vec m) (w : Vec (q+1)) :
    hessian D y w = normalBlock D.g y w := by
  let f := fun x => D.g (y,x)
  have sm : ContDiff ℝ ∞ f := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have differentiable := (sm.fderiv_right (by simp : (∞ : WithTop ℕ∞)+1 ≤ ∞)).differentiable (by simp)
  apply ext_inner_right ℝ
  intro u
  rw [symmetry, hessian_inner,normalBlock,riesz_grad,InnerProductSpace.toDual_symm_apply]
  have fd := ((differentiable (0 : Vec (q+1))).hasFDerivAt.clm_apply
    (hasFDerivAt_const w (0 : Vec (q+1)))).fderiv
  rw [fd]
  simp [f]
def stableSpace (D : Data m q) (y : Vec m) : Submodule ℝ (Vec (q+1)) :=
  (innerSL ℝ (D.v y)).ker

theorem maps_stable (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet)
    {w : Vec (q+1)} (hw : w ∈ stableSpace D y) :
    w - hessian D y w ∈ stableSpace D y := by
  change inner ℝ (D.v y) w = 0 at hw
  change inner ℝ (D.v y) (w-hessian D y w) = 0
  rw [inner_sub_right,hw,real_inner_comm (hessian D y w) (D.v y),symmetry,hessian_eq,D.eig y hy,
    real_inner_smul_left,hw,mul_zero,sub_zero]

def stableStep (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    stableSpace D y →L[ℝ] stableSpace D y :=
  (((ContinuousLinearMap.id ℝ _ - hessian D y).comp
    (stableSpace D y).subtypeL).codRestrict (stableSpace D y)
    (fun w => maps_stable D y hy w.property))

private theorem real_quotient {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : V →L[ℝ] V) (w : V) :
    S.rayleighQuotient w = inner ℝ (S w) w / ‖w‖^2 := rfl

private theorem abs_rayleigh_bound (a u d : ℝ) (hu : 0 < u)
    (lo : d*u ≤ a) (hi : a ≤ (2-d)*u) : |(u-a)/u| ≤ 1-d := by
  rw [abs_div,abs_of_pos hu,div_le_iff₀ hu]
  exact abs_le.mpr ⟨by linarith only [hi],by linarith only [lo]⟩

private theorem step_inner (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet)
    (w u : stableSpace D y) :
    inner ℝ (stableStep D y hy w) u =
      inner ℝ ((w : Vec (q+1)) - hessian D y w) (u : Vec (q+1)) := rfl

private theorem stable_rayleigh (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet)
    (w : stableSpace D y) : |(stableStep D y hy).rayleighQuotient w| ≤ 1-D.gap := by
  by_cases zero : w = 0
  · subst w
    rw [ContinuousLinearMap.rayleighQuotient_apply_zero,abs_zero]
    exact sub_nonneg.mpr D.gap_le_one
  have hw : inner ℝ (D.v y) (w : Vec (q+1)) = 0 := w.property
  obtain ⟨hl,hu⟩ := D.stable y hy _ hw
  rw [real_quotient,step_inner,inner_sub_left,real_inner_self_eq_norm_sq,
    hessian_eq]
  have hn : 0 < ‖w‖^2 := pow_pos (norm_pos_iff.mpr zero) _
  exact abs_rayleigh_bound _ _ _ hn hl hu

theorem stable_contraction (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    ‖stableStep D y hy‖ ≤ 1 - D.gap := by
  have sym : (stableStep D y hy).IsSymmetric := by
    intro w u
    change inner ℝ ((w : Vec _) - hessian D y w) (u : Vec _) =
      inner ℝ (w : Vec _) ((u : Vec _) - hessian D y u)
    rw [inner_sub_left,inner_sub_right,symmetry,real_inner_comm (hessian D y u) _]
  rw [(stableStep D y hy).norm_eq_iSup_rayleighQuotient sym]
  exact ciSup_le (stable_rayleigh D y hy)

/-- Actual GD supplies the stable multiplier and the critical multiplier.
Every homogeneous stable jet can therefore be solved, including degree zero. -/
theorem solve_stable_jet (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet)
    (j : ℕ) (R : StableForm (stableSpace D y) j) :
    ∃! P : StableForm (stableSpace D y) j, (1-D.s y) • P -
      P.compContinuousLinearMap (fun _ => stableStep D y hy) = R := by
  have hs := D.top_sep y hy
  have hs1 : 1 < D.s y := by linarith [D.gap_le_one]
  cases j with
  | zero => exact homological_zero_unique _ (by linarith) _ _
  | succ j =>
    apply homological_unique
    have hc := stable_contraction D y hy
    have h1 : ‖stableStep D y hy‖ ≤ 1 := by linarith [D.gap_pos]
    have power : ‖stableStep D y hy‖^j ≤ 1 :=
      pow_le_one₀ (stableStep D y hy).opNorm_nonneg h1
    rw [pow_succ,abs_of_neg (by linarith : 1-D.s y < 0)]
    exact (mul_le_of_le_one_left (stableStep D y hy).opNorm_nonneg power).trans_lt (by linarith)

#print axioms hessian_eq
#print axioms stable_contraction
#print axioms solve_stable_jet

end EoS.R5.Flat.Spectrum

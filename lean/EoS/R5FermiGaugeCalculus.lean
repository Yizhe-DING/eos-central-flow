module
public import EoS.R5FermiForceDivision
public import EoS.R5FlatSpectrum

/-! R5-04. Target: invariant normal gradients and jets in orthogonal fiber
coordinates. Progress: use the linear isometry chain rule fiber by fiber.
Next: construct the adapted flat data and identify its scalar coefficients. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Filter Set
open scoped ContDiff Topology InnerProductSpace
variable {m q n : ℕ}

theorem grad_isometry (O : Vec n ≃ₗᵢ[ℝ] Vec n) {f : Vec n → ℝ} (hf : Differentiable ℝ f) (z : Vec n) :
    O (Flat.grad (fun x => f (O x)) z) = Flat.grad f (O z) := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨v,rfl⟩ := O.surjective w
  rw [O.inner_map_map,Flat.grad_pairing,Flat.grad_pairing]
  exact congrArg (fun L : Vec n →L[ℝ] ℝ => L v)
    (((hf (O z)).hasFDerivAt.comp z O.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv)

private theorem partial_isometry (O : Vec n ≃ₗᵢ[ℝ] Vec n) {f : Vec n → ℝ}
    (hf : Differentiable ℝ f) (v z : Vec n) :
    fderiv ℝ (fun x => f (O x)) z v = fderiv ℝ f (O z) (O v) :=
  congrArg (fun L : Vec n →L[ℝ] ℝ => L v)
    (((hf (O z)).hasFDerivAt.comp z O.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv)

private theorem smooth_dir {f : Vec n → ℝ} (hf : ContDiff ℝ ∞ f) (v : Vec n) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem hess_isometry (O : Vec n ≃ₗᵢ[ℝ] Vec n) {f : Vec n → ℝ}
    (hf : ContDiff ℝ ∞ f) (z v w : Vec n) :
    Flat.hess (fun x => f (O x)) z v w = Flat.hess f (O z) (O v) (O w) := by
  unfold Flat.hess
  simp_rw [partial_isometry O (hf.differentiable (by simp))]
  exact partial_isometry O ((smooth_dir hf (O v)).differentiable (by simp)) w z

theorem block_isometry (O : Vec n ≃ₗᵢ[ℝ] Vec n) {f : Vec n → ℝ}
    (hf : ContDiff ℝ ∞ f) (v : Vec n) :
    O (Flat.grad (fun z => fderiv ℝ (fun x => f (O x)) z v) 0) =
      Flat.grad (fun z => fderiv ℝ f z (O v)) 0 := by
  simp_rw [partial_isometry O (hf.differentiable (by simp))]
  simpa only [map_zero] using grad_isometry O ((smooth_dir hf (O v)).differentiable (by simp)) 0

theorem cubic_isometry (O : Vec n ≃ₗᵢ[ℝ] Vec n) {f : Vec n → ℝ}
    (hf : ContDiff ℝ ∞ f) (v : Vec n) :
    O (Flat.grad (fun z => Flat.hess (fun x => f (O x)) z v v) 0) =
      Flat.grad (fun z => Flat.hess f z (O v) (O v)) 0 := by
  simp_rw [hess_isometry O hf]
  have sg := smooth_dir (smooth_dir hf (O v)) (O v)
  simpa only [Flat.hess,map_zero] using grad_isometry O (sg.differentiable (by simp)) 0

#print axioms grad_isometry
#print axioms hess_isometry
#print axioms block_isometry
#print axioms cubic_isometry
end EoS.R5.FermiCore

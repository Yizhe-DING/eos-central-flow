module
public import EoS.R5ConeStatement

/-! The two cone classes contain every unperturbed flat GD orbit. The exact
identity of observables preserves the frozen action and normal covariance. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone
open Flat (Vec Pt)
variable {m q : ℕ}

theorem zero_admissible (mode : FiberBound) (D : Flat.Data m q) :
    AdmissibleFor mode D (fun _ _ => 0) := by
  intro K hK y hy
  refine ⟨D.openSet,D.isOpen,hy,Set.Subset.rfl,1,1,one_pos,one_pos,?_⟩
  intro z hz ξ ε hc
  have hw : 0 ≤ scale D ε z ξ := add_nonneg hc.2.1 (sq_nonneg _)
  have cubic := mul_nonneg hw (Real.sqrt_nonneg (scale D ε z ξ))
  constructor
  · simpa using cubic
  · simpa using sq_nonneg (scale D ε z ξ)
  · refine ⟨0,hasFDerivWithinAt_const ..,?_⟩
    cases mode with
    | isotropic => simpa [FiberBound.holds] using hw
    | split => simp [FiberBound.holds,hw,mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)]
  · exact ⟨0,hasFDerivWithinAt_const ..,by simpa using cubic⟩
  · simpa using sq_nonneg (scale D ε z ξ)
  · simpa [Flat.perp] using cubic

def ofFlat (D : Flat.Data m q) : Data m q :=
  ⟨D, Robust.euclideanMetric D.openSet, fun _ _ => 0⟩

@[simp] theorem ofFlat_flat (D : Flat.Data m q) : (ofFlat D).flat = D := rfl
@[simp] theorem ofFlat_reference (D : Flat.Data m q) :
    reference (ofFlat D) = Robust.ofFlat D := rfl

@[simp] theorem ofFlat_step (D : Flat.Data m q) (ε : ℝ) : step (ofFlat D) ε = Flat.gd D ε := by
  funext p
  change Robust.step (Robust.ofFlat D) ε p + 0 = _
  rw [add_zero,Robust.ofFlat_step]

theorem flat_of_core (mode : FiberBound)
    (core : CoreFor (fun D => AdmissibleFor mode D.flat D.remainder)) :
    Flat.TrackingBoundedStatement ∧ Flat.DriftStatement ∧ Flat.CovarianceStatement := by
  refine ⟨?_,?_,?_⟩
  · intro m q hm D T Y hT flow
    simpa only [ofFlat_flat,ofFlat_step] using core.1 m q hm (ofFlat D)
      (zero_admissible mode D) T Y hT ((Robust.ofFlat_flow D T Y).2 flow)
  · intro m q hm D T Y hT flow
    simpa only [ofFlat_flat,ofFlat_step,action,kappa,ofFlat_reference,
      Robust.ofFlat_action,Robust.ofFlat_kappa] using core.2.1 m q hm (ofFlat D)
      (zero_admissible mode D) T Y hT ((Robust.ofFlat_flow D T Y).2 flow)
  · intro m q hm D T Y hT flow
    simpa only [ofFlat_flat,ofFlat_step,sigma2,ofFlat_reference,Robust.ofFlat_sigma2] using
      core.2.2 m q hm (ofFlat D) (zero_admissible mode D) T Y hT ((Robust.ofFlat_flow D T Y).2 flow)

#print axioms zero_admissible
#print axioms flat_of_core
end EoS.R5.Cone

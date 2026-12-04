module

public import EoS.R5FermiCoreStatement

/-! Concrete nonemptiness target on the positive first-coordinate hemisphere.
The radial cutoff leaves the numerical experiment unchanged throughout its
sampled annulus. The Hessian inequality tests the Christoffel term itself. -/
@[expose] public section
noncomputable section

namespace EoS.R5.FermiCore.SphereWitness
open Flat (Vec)
open scoped ContDiff

def Statement : Prop :=
  ∃ (D : Data 2 0 3) (χ : ℝ → ℝ), ContDiff ℝ ∞ χ ∧
    (∀ r ≤ (1/2 : ℝ), χ r = 0) ∧ (∀ r ∈ Set.Ioo (3/4 : ℝ) (5/4), χ r = 1) ∧
    (∀ z : Vec 3, let r := ‖z‖
                  let u := z 2 / r
                  let v := z 1 / r
                  D.g z = χ r * ((2 + u - 3/5) * (r-1)^2/2) ∧
                    D.h z = χ r * (-(u-3/5) - (4/5)*v)) ∧
    (∀ y ∈ D.flat.openSet, ‖D.gamma y‖ = 1 ∧ 0 < D.gamma y 0 ∧
      ∀ ξ, D.frame y ξ = (ξ 0) • D.gamma y) ∧
    ∃ (T : ℝ) (Y : ℝ → Vec 2), 0 < T ∧
      D.gamma (Y 0) = Flat.Witness.vec3 (4/5) 0 (3/5) ∧
      D.metric.gram (Y 0) ≠ ContinuousLinearEquiv.refl ℝ (Vec 2) ∧
      (∃ v, Robust.metricHessDiag D.metric D.flat.s (Y 0) v ≠
        Flat.hess D.flat.s (Y 0) v v) ∧
      Robust.flowField (Cone.reference (asCone D)) (Y 0) ≠ 0 ∧ Cone.Flow (asCone D) T Y

end EoS.R5.FermiCore.SphereWitness

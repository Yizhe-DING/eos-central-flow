module
public import EoS.R5FermiCoreStatement
public import EoS.R5ParabolicTiltStatement

/-! A positive-time Fermi instance for the specified parabolic cylinder, in
arclength coordinates. The velocity, variance and drift rate are evaluated
at the origin of the critical arc. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ParabolicTilt
open Flat (Vec)
open Flat.Witness (vec2 embed curvedG)

def FermiWitnessStatement : Prop :=
  ∃ (D : FermiCore.Data 2 0 3) (T : ℝ) (Y : ℝ → Vec 2),
    0 < T ∧ Y 0 = 0 ∧ Cone.Flow (FermiCore.asCone D) T Y ∧
    FermiCore.IsometricCoordinates D ∧ D.g = curvedG ∧ D.h = tilt ∧
    (∀ y ∈ D.flat.openSet, let z := D.gamma y
      z = embed (vec2 (z 0) (y 1)) ∧ arclength (z 0) = y 0) ∧
    Robust.flowField (Cone.reference (FermiCore.asCone D)) 0 = vec2 1 0 ∧
    Cone.sigma2 (FermiCore.asCone D) 0 = 2 ∧
    Cone.kappa (FermiCore.asCone D) 0 = -1

end EoS.R5.ParabolicTilt

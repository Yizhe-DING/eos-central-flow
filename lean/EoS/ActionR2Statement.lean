module

public import EoS.Prelude

@[expose] public section
noncomputable section
namespace EoS.ClassA

/-- Potential for the frozen coefficients c = -1, d = 1. -/
def frozenV (ℓ : ℝ) : ℝ := -ℓ + Real.exp (2*ℓ)/4

/-- Positive momentum on the energy level through (−E,0), extended by zero. -/
def seedMomentum (E ℓ : ℝ) : ℝ := Real.sqrt (2*(frozenV (-E) - frozenV ℓ))

/-- The area between the two momentum graphs divided by 2π.
The support clause below verifies the integration endpoints. -/
def seedAction (E : ℝ) : ℝ :=
  (∫ ℓ in (-(2*(E+1)))..(4*(E+1)), seedMomentum E ℓ) / Real.pi

/-- Entry action for depleted seeds of the scalar affine-sharpness class. -/
def EntryActionStatement : Prop := ∀ E : ℝ, 1 ≤ E →
  (∀ ℓ : ℝ, ℓ ≤ -(2*(E+1)) ∨ 4*(E+1) ≤ ℓ → seedMomentum E ℓ = 0) ∧
  E * Real.sqrt E / (4*Real.pi) ≤ seedAction E ∧
  seedAction E ≤ 12*(1+E)*Real.sqrt (1+E)/Real.pi

end EoS.ClassA

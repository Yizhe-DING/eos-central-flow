module

public import EoS.R4NoiseSharpStatement

@[expose] public section
noncomputable section
namespace EoS.R4.NoisyAction
open MeasureTheory Set
open scoped ENNReal

/-- Entire-window physical displacement from the projected scalar equilibrium. -/
def positionExits (ε ν a B : ℝ) (k : ℕ) : Set Stream :=
  {ω | ∃ j ≤ k, B*Real.sqrt ε < |(rawSampled ε ν j (Real.sqrt ε*a,0) ω).2|}

def WeakPositionLaw : Prop := ∀ T M : ℝ, 0≤T → 0≤M →
  ∃ B C μ : ℝ, 0<B ∧ 0<C ∧ 0<μ ∧ ∀ ε ν E a : ℝ,
  0<ε → ε≤μ → 0≤ν → ν≤ε → 0≤E → E≤M → |a|=Real.exp (-E) →
  ∀ k : ℕ, (k:ℝ)*ε≤T → streamLaw k (positionExits ε ν a B k) ≤
    ENNReal.ofReal (C*(Real.sqrt ε+(ν/ε)^2))

end EoS.R4.NoisyAction

module

public import EoS.R3ExtensionStatement
public import EoS.R3ActionStatement

@[expose] public section
noncomputable section
namespace EoS.R3.Extension
open EoS.R3.Action

/-- Fixed-window action limit on the same smooth loss family as raw GD
    tracking, including arbitrary fifth-order transverse remainders. -/
def ExtensionActionStatement : Prop := ∀ A, Good A → ∀ D : Data A, ∀ T M η : ℝ,
  0 ≤ T → 0 ≤ M → 0 < η → ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x₀ : ℝ,
    0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M → |x₀| = Real.sqrt ε * Real.exp (-E) →
      ∀ k : ℕ, (k:ℝ)*ε ≤ T →
        |stateArea A ε (rawOrbit D ε x₀ k) -
          stateArea A ε (rawOrbit D ε x₀ 0) * A ((k:ℝ)*ε)/A 0| ≤ η

end EoS.R3.Extension

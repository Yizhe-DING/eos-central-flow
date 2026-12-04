module

public import EoS.R3ConfinementStatement

@[expose] public section
noncomputable section
namespace EoS.R3.Action

/-- A single, state-dependent first correction to the instantaneous area
has cubic local defect after dividing out the growth of the confinement model. -/
def ConfLocalStatement : Prop := ∃ correction : ℝ → ℝ → ℝ, ∀ B : ℝ, 1 ≤ B →
  ∃ L : ℝ, 1 ≤ L ∧ ∀ l u : ℝ, |l| ≤ B → |u| ≤ B →
    |correction l u| ≤ L ∧ |envF 1 l u| ≤ L ∧ ∀ t : ℝ, 0 < t → t ≤ 1/L →
    let l' := fastL t l u
    let u' := fastP 1 1 t l u
    |(envF 1 l' u' + t*correction l' u') -
      Real.exp (2*t^2)*(envF 1 l u + t*correction l u)| ≤ L*t^3

end EoS.R3.Action

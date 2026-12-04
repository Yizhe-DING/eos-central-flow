module

public import EoS.R3AveragingStatement

@[expose] public section
noncomputable section
namespace EoS.R3.Action

/-- Uniform compactness of the area sublevels over a compact positive
    interval of the frozen tilt parameter. -/
def AreaCoerciveStatement : Prop := ∀ B : ℝ, 1 ≤ B → ∀ C : ℝ, 0 ≤ C →
  ∃ K : ℝ, 1 ≤ K ∧ ∀ b l u : ℝ, 1/2 ≤ b → b ≤ B →
    envF b l u ≤ C → |l| ≤ K ∧ |u| ≤ K

end EoS.R3.Action

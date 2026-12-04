module

public import EoS.R3ActionStatement

@[expose] public section
noncomputable section
namespace EoS.R3.Action
open scoped ContDiff

/-- Smooth coordinate through the bottom of the universal well, including
the nonzero derivative there, and global invertibility of the coordinate. -/
def ChartStatement : Prop := ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = 0 ∧
  (∀ w, g w ^ 2 = 2*(W w-1/2)) ∧ (∀ w, 0 < deriv g w) ∧
  Function.Bijective g ∧ deriv g 0 = Real.sqrt 2

end EoS.R3.Action

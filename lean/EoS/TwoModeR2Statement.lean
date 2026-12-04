module

public import EoS.Statements

@[expose] public section
noncomputable section
namespace EoS.TwoMode

/-- Instability of a specified escaping solution in the original coordinates:
perturb its initial amplitude, with both entries nonzero and with U(0)=0. -/
def AxisInstabilityStatement : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ a b u v w : ℝ → ℝ,
    Solves a b u v w ∧ 0 < a 0 ∧ 0 < b 0 ∧
    |a 0 - Real.sqrt 2| + |b 0| < ρ ∧
    u 0 = 0 ∧ v 0 = 0 ∧ w 0 = 0 ∧
    ∀ R : ℝ, ∃ t : ℝ, 0 ≤ t ∧ R < |v t|

end EoS.TwoMode

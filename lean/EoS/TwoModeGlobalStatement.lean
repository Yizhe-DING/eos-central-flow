module

public import EoS.Statements

@[expose] public section
noncomputable section
namespace EoS.TwoMode

/-- Completeness of the polynomial vector field in its original five coordinates. -/
def GlobalExistenceStatement : Prop :=
  ∀ a₀ b₀ u₀ v₀ w₀ : ℝ, ∃ a b u v w : ℝ → ℝ,
    Solves a b u v w ∧ a 0 = a₀ ∧ b 0 = b₀ ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀

end EoS.TwoMode

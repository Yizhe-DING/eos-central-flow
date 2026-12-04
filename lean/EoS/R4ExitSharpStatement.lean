module

public import EoS.R4ExitStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Exit

/-- Sharp leading coefficient of the first physical exit time. -/
def SharpLifetimeStatement : Prop := ∀ δ : ℝ, 0<δ →
  ∃ μ : ℝ, 0<μ ∧ ∀ ε : ℝ, 0<ε → ε≤μ →
    ∃ k : ℕ, FirstExit ε k ∧ |(k:ℝ)*ε/Real.log (1/ε)-3/4|≤δ

end EoS.R4.Exit

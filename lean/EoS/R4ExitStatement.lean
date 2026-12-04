module

public import EoS.Statements

@[expose] public section
noncomputable section
namespace EoS.R4.Exit

def FirstExit (ε : ℝ) (k : ℕ) : Prop :=
  1/4 < |(Confinement.orbit ε (Real.sqrt ε,0) k).2| ∧
  ∀ j<k, |(Confinement.orbit ε (Real.sqrt ε,0) j).2| ≤ 1/4

def LowerStatement : Prop := ∃ c μ : ℝ, 0<c ∧ 0<μ ∧ ∀ ε : ℝ, 0<ε → ε≤μ →
  ∃ k : ℕ, FirstExit ε k ∧ c*Real.log (1/ε) ≤ k*ε

def UpperStatement : Prop := ∃ c μ : ℝ, 0<c ∧ 0<μ ∧ ∀ ε : ℝ, 0<ε → ε≤μ →
  ∃ k : ℕ, FirstExit ε k ∧ (k:ℝ)*ε ≤ c*Real.log (1/ε)

def LifetimeStatement : Prop := ∃ c₁ c₂ μ : ℝ, 0<c₁ ∧ 0<c₂ ∧ 0<μ ∧
  ∀ ε : ℝ, 0<ε → ε≤μ → ∃ k : ℕ, FirstExit ε k ∧
    c₁*Real.log (1/ε) ≤ (k:ℝ)*ε ∧ (k:ℝ)*ε ≤ c₂*Real.log (1/ε)

end EoS.R4.Exit

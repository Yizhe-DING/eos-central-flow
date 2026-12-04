module

public import EoS.R3AveragingStatement

@[expose] public section
noncomputable section
namespace EoS.R3.Action

def confArea (ε : ℝ) (p : ℝ × ℝ) := envF 1
  (Real.log (|p.1|/Real.sqrt ε)) (p.2/Real.sqrt ε)

def ConfCompactStatement : Prop := ∀ T M : ℝ, 0 ≤ T → 0 ≤ M →
  ∃ K : ℝ, 1 ≤ K ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x : ℝ,
  0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M → |x| = Real.sqrt ε * Real.exp (-E) →
  ∀ k : ℕ, (k:ℝ)*ε ≤ T →
    let p := Confinement.orbit ε (x,0) k
    p.1 ≠ 0 ∧ |Real.log (|p.1|/Real.sqrt ε)| ≤ K ∧ |p.2/Real.sqrt ε| ≤ K

def ConfinementDriftStatement : Prop := ∀ T M η : ℝ, 0 ≤ T → 0 ≤ M → 0 < η →
  ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x : ℝ, 0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M →
  |x| = Real.sqrt ε * Real.exp (-E) → ∀ k : ℕ, (k:ℝ)*ε ≤ T →
  |confArea ε (Confinement.orbit ε (x,0) k) -
    Real.exp (2*((k:ℝ)*ε))*confArea ε (x,0)| ≤ η

end EoS.R3.Action

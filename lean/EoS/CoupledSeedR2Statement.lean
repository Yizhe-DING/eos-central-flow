module

public import EoS.ClassACoupledStatement

@[expose] public section
noncomputable section
namespace EoS.Coupled

/-- Matching position estimates for the moving center flow from a seed of any
depletion. The upper bound controls both valley coordinates simultaneously. -/
def CoupledSeedStatement : Prop := ∀ (D : Coeff) (T E ε x z₀ : ℝ),
  0 < T → 0 ≤ E → 0 < ε → |x| = Real.sqrt ε * Real.exp (-E) →
  ε*ClassA.budget T (1+2*E) ≤ 1/65536 → Real.sqrt (ε*(1+E)) ≤ T →
  let z := orbit D ε ⟨x,0,z₀⟩
  let R := Real.sqrt (ε*ClassA.budget T (1+2*E))
  (∀ k : ℕ, (k:ℝ)*ε ≤ T →
    |(z k).z-(z₀+k*ε)| ≤ 2*R^2*(T+R) ∧
    |(z k).y| + |(z k).z-(z₀+k*ε)| ≤ (3+2*T)*R) ∧
  ∃ k : ℕ, (k:ℝ)*ε ≤ T ∧ Real.sqrt (ε*(1+E))/1024 ≤ (z k).y

end EoS.Coupled

module

public import EoS.StatementsR2

@[expose] public section
noncomputable section
namespace EoS.ClassA

/-- Depletion E=0 is included. The unit seed still starts below the
equilibrium squared amplitude 2, producing a natural-scale excursion. -/
def AllSeedExcursionStatement : Prop := ∀ (D : Coeff) (T E ε x : ℝ),
  0 < T → 0 ≤ E → 0 < ε → |x| = Real.sqrt ε * Real.exp (-E) →
  ε*budget T (1+2*E) ≤ 1/65536 → Real.sqrt (ε*(1+E)) ≤ T →
  (∀ k : ℕ, (k:ℝ)*ε ≤ T →
    |(orbit D ε x 0 k).2| ≤ Real.sqrt (ε*budget T (1+2*E))) ∧
  ∃ k : ℕ, (k:ℝ)*ε ≤ T ∧
    Real.sqrt (ε*(1+E))/1024 ≤ (orbit D ε x 0 k).2

end EoS.ClassA

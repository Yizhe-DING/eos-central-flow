module

public import EoS.ClassAData

@[expose] public section
noncomputable section
namespace EoS.ClassA

/-- Uniform squared position coefficient for data of normalized size at most M. -/
def budget (T M : ℝ) : ℝ := 8 * (16 + 3*M) * Real.exp (512*(3*T+4))

def moment (D : Coeff) (ε x y : ℝ) (k L : ℕ) : ℝ :=
  (∑ j ∈ Finset.range L, q ε (orbit D ε x y (k+j)).1) / L

/-- Any finite horizon, a compact set of normalized initial amplitudes, and
an initial normal offset. M can also grow as long as ε times the budget is small. -/
def BoundaryStatement : Prop :=
  ∀ (D : Coeff) (T M ε x y : ℝ), 0 ≤ T → 0 ≤ M → 0 < ε → x ≠ 0 →
    y^2/ε + q ε x + |Real.log (q ε x)| ≤ M →
    ε * budget T M ≤ 1/65536 →
    (∀ k : ℕ, k*ε ≤ T →
      (orbit D ε x y k).1 ≠ 0 ∧ |(orbit D ε x y k).1| ≤ Real.sqrt (ε * budget T M) ∧
        |(orbit D ε x y k).2| ≤ Real.sqrt (ε * budget T M)) ∧
    (∀ k L : ℕ, 0 < L → (k+L : ℕ)*ε ≤ T →
      |moment D ε x y k L - 2| ≤ 4 * Real.sqrt (ε * budget T M) / (L*ε))

/-- Uniform matching excursion for depleted seeds before the end of any
positive fixed horizon. The total oscillatory action is a separate question. -/
def SeedExcursionStatement : Prop :=
  ∀ (D : Coeff) (T E ε x : ℝ), 0 < T → 1 ≤ E → 0 < ε →
    |x| = Real.sqrt ε * Real.exp (-E) →
    ε * budget T (1 + 2*E) ≤ 1/65536 → Real.sqrt (ε*(1+E)) ≤ T →
    (∀ k : ℕ, k*ε ≤ T → |(orbit D ε x 0 k).2| ≤ Real.sqrt (ε * budget T (1+2*E))) ∧
    (∃ k : ℕ, k*ε ≤ T ∧ Real.sqrt (ε*(1+E))/64 ≤ (orbit D ε x 0 k).2)

end EoS.ClassA

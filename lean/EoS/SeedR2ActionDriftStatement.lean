module

public import EoS.ActionR2Statement
public import EoS.StatementsR2

@[expose] public section
noncomputable section
namespace EoS.ClassA

/-- Positive branch of momentum on a frozen Hamiltonian level, extended by zero. -/
def levelMomentum (H ℓ : ℝ) : ℝ := Real.sqrt (2*(H-frozenV ℓ))

/-- The area between the positive and negative momentum graphs, divided by 2π. -/
def levelAction (H : ℝ) : ℝ :=
  (∫ ℓ in (-(2*(H+1)))..(4*(H+1)), levelMomentum H ℓ) / Real.pi

/-- H in the canonical log-amplitude and rescaled sharpness coordinates. -/
def orbitHamiltonian (ε x y : ℝ) : ℝ :=
  y^2/(2*ε) + q ε x/4 - Real.log (q ε x)/2

/-- On the full fixed horizon the action has a modulus from its entry value.
In particular its relative change vanishes on slow windows shrinking to zero,
uniformly for depleted seeds with ε(1+E) tending to zero. -/
def ActionDriftStatement : Prop := ∀ (D : Coeff) (T E ε x : ℝ),
  0 ≤ T → 1 ≤ E → 0 < ε → |x| = Real.sqrt ε * Real.exp (-E) →
  let B := budget T (1+2*E)
  let R := Real.sqrt (ε*B)
  ε*B ≤ 1/65536 → ∀ k : ℕ, (k:ℝ)*ε ≤ T →
    let z := orbit D ε x 0 k
    let H := orbitHamiltonian ε z.1 z.2
    |H-frozenV (-E)| ≤ 512*B*((k:ℝ)*ε+R) ∧
    |levelAction H-seedAction E| ≤
      6*(1024*(T+1)*B+1)*Real.sqrt (1024*B*((k:ℝ)*ε+R))/Real.pi

end EoS.ClassA

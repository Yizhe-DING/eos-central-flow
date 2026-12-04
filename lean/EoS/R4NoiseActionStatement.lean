module

public import EoS.R4ActionLocalStatement
public import Mathlib.MeasureTheory.Constructions.UnitInterval

@[expose] public section
noncomputable section
namespace EoS.R4.NoisyAction

open MeasureTheory EoS.R4.Action
open scoped ENNReal unitInterval

/-- The raw step of the scalar member s=2+r+r², h=-r in signed scaled coordinates.
The innovation in the original x variable equals sqrt(ε) times the second argument. -/
def update (t v : ℝ) (p : Phase) : Phase :=
  let q := scaled 2 0 0 0 t p
  (q.1+v,q.2)

/-- Finite-horizon hitting probability with independent uniform [-1,1] innovations.
Each backward transition integrates an independent uniform magnitude and a fair sign. -/
def risk (t τ target η : ℝ) (n : ℕ) (p : Phase) : ℝ≥0∞ :=
  if p.1=0 ∨ η ≤ |oscArea p-target| then 1 else
    match n with
    | 0 => 0
    | k+1 => ∫⁻ v : I, (risk t τ target η k (update t (τ*(v:ℝ)) p) +
                          risk t τ target η k (update t (-(τ*(v:ℝ))) p))/2

/-- Uniform probability bound on the entire bounded-seed trajectory. -/
def WeakActionLaw : Prop := ∀ T M η : ℝ, 0 ≤ T → 0 ≤ M → 0 < η →
  ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε ν E a : ℝ,
  0 < ε → ε ≤ μ → 0 ≤ ν → ν ≤ ε → 0 ≤ E → E ≤ M → |a|=Real.exp (-E) →
  ∀ k : ℕ, (k:ℝ)*ε ≤ T →
    risk (Real.sqrt ε) (ν/Real.sqrt ε) (oscArea (a,0)) η k (a,0) ≤
      ENNReal.ofReal (C * (Real.sqrt ε + (ν/ε)^2))

end EoS.R4.NoisyAction

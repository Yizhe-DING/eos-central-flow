module

public import EoS.R4NoisePaths

@[expose] public section
noncomputable section
namespace EoS.R4.NoisyAction
open EoS.R3.Action Set MeasureTheory
open scoped ENNReal

/-- A3 sharpness action of the scalar model, evaluated in the original coordinates. -/
def rawSharp (δ : ℝ) (p : X) :=
  envF 1 (Real.log (|p.1|/δ)) ((p.2+p.2^2)/δ)

def sharpExits (ε ν a η : ℝ) (k : ℕ) : Set Stream :=
  let δ := Real.sqrt ε
  {ω | ∃ j ≤ k, (fun q : X => q.1=0 ∨ η ≤ |rawSharp δ q-rawSharp δ (δ*a,0)|)
      (rawSampled ε ν j (δ*a,0) ω)}

def SharpWeakLaw : Prop := ∀ T M η : ℝ, 0≤T → 0≤M → 0<η →
  ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ ε ν E a : ℝ,
  0<ε → ε≤μ → 0≤ν → ν≤ε → 0≤E → E≤M → |a|=Real.exp (-E) →
  ∀ k : ℕ, (k:ℝ)*ε≤T → streamLaw k (sharpExits ε ν a η k) ≤
    ENNReal.ofReal (C*(Real.sqrt ε+(ν/ε)^2))

end EoS.R4.NoisyAction

module

public import EoS.R4GaussianStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss

/-- Fixed-window joint exit bound under the canonical countable iid Gaussian product. -/
def GaussianIIDLaw : Prop := ∀ (D : Data) T Y, 0≤T → Flow D T Y →
  ∀ M η : ℝ, 0≤M → 0<η → ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ ε ν E x : ℝ,
  0<ε → ε≤μ → 0≤ν → ν≤ε → 0≤E → E≤M → |x|=Real.sqrt ε*Real.exp (-E) →
  ∀ k : ℕ, (k:ℝ)*ε≤T → NoiseR3.gaussianNoise (jointExit D ε ν Y E x η k) ≤
    ENNReal.ofReal (C*(Real.sqrt ε+(ν/ε)^2))

end EoS.R4.Gauss

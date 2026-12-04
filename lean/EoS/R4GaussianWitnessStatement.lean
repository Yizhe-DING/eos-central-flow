module

public import EoS.R4GaussianSlidingStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss

/-- Positive Gaussian innovations at every finite step up to a unit slow-time horizon. -/
def GaussianSlidingWitness : Prop := ∀ η : ℝ, 0<η → ∃ C μ : ℝ, 0<C ∧ 0<μ ∧
  ∀ ε : ℝ, 0<ε → ε≤μ →
    let k := ⌊1/ε⌋₊
    law k (slidingExit ε (ε^2) 0 (Real.sqrt ε) η k)≤ENNReal.ofReal (C*Real.sqrt ε)

end EoS.R4.Gauss

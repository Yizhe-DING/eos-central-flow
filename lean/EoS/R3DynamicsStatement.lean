module

public import EoS.R3QuarticStatement

@[expose] public section
noncomputable section
namespace EoS.R3.Action

/-- Scalar slow equations satisfied by the explicit limits of the three raw maps. -/
def SlowEquationsStatement : Prop := ∀ A : ℝ → ℝ, Good A → ∀ I ψ t : ℝ,
  HasDerivAt (fun s => I*A s/A 0) ((deriv A t/A t)*(I*A t/A 0)) t ∧
  HasDerivAt (fun s => I*Real.exp (2*s)) (2*(I*Real.exp (2*t))) t ∧
  HasDerivAt (fun s => I*quarticGain ψ s) (16*ψ*(1+t)*(I*quarticGain ψ t)) t

end EoS.R3.Action

module

public import EoS.R3ActionStatement

@[expose] public section
noncomputable section
namespace EoS.R4
open Filter Topology

/-- Leading area of the full single well at high energy, with a quantitative
remainder in the normalized coordinates. -/
def LargeAreaStatement : Prop :=
  (∀ e : ℝ, 1≤e → |Real.pi*R3.Action.J e-(2*Real.sqrt 2/3)*e*Real.sqrt e| ≤ 2*e) ∧
  ∀ b d : ℝ, 0<b → 0<d →
    Tendsto (fun H : ℝ => R3.Action.area b d H/(H*Real.sqrt H)) atTop
      (𝓝 (2*Real.sqrt 2/(3*Real.pi*b)))

end EoS.R4

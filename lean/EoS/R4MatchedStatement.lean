module

public import EoS.R4Statement

@[expose] public section
noncomputable section
namespace EoS.R4

/-- The full matched-tilt family has an exact period two and positive rate. -/
def MatchedStatement : Prop := ∀ D : Data, D.h = -D.s → D.φ=0 → D.ψ=0 → D.B=0 →
  ∀ z : ℝ, normalH D z < 0 ∧ speed D z=0 ∧ kappa D z=2*(slope D z)^2 ∧
  ∀ ε x : ℝ, 0<ε → x^2=2*ε →
    gd D ε ⟨x,0,z⟩=⟨-x,0,z⟩ ∧ gd D ε ⟨-x,0,z⟩=⟨x,0,z⟩

end EoS.R4

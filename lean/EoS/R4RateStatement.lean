module

public import EoS.R4TransportStatement

@[expose] public section
noncomputable section
namespace EoS.R4

def BoundedRateStatement : Prop := ∀ (D : Data) T Y, 0 ≤ T → Flow D T Y →
  ∀ M : ℝ, 0 ≤ M → ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E x : ℝ,
  0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M → |x|=Real.sqrt ε*Real.exp (-E) →
  ∀ k : ℕ, (k:ℝ)*ε ≤ T →
    let p := orbit D ε x (Y 0) k
    |p.r|+max |p.z-Y ((k:ℝ)*ε)|
      |physical D ε p-physical D ε ⟨x,0,Y 0⟩*factor D Y ((k:ℝ)*ε)| ≤ C*Real.sqrt ε

end EoS.R4

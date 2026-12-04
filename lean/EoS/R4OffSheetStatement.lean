module

public import EoS.R4Scaled

@[expose] public section
noncomputable section
namespace EoS.R4

/-- Euclidean normal force and squared sharpness gradient at the observed valley point. -/
def offB (D : Data) (y : Plane) := -(pr D.s y*pr D.h y+pz D.s y*pz D.h y)
def offD (D : Data) (y : Plane) := (pr D.s y)^2+(pz D.s y)^2

def offPhysical (D : Data) (ε : ℝ) (p : Point) :=
  let y := (p.r,p.z)
  let b := offB D y
  let d := offD D y
  let l := Real.log (|p.x|/Real.sqrt ε)
  let u := (D.s y-2)/Real.sqrt ε
  R3.Action.area b d (u^2/2 + R3.Action.V b d l)

/-- Uniform equivalence of the two measured actions and the raw off-sheet drift
law on the same initial conditions and fixed slow-time horizon as A3. -/
def OffSheetStatement : Prop := ∀ (D : Data) T Y, 0 ≤ T → Flow D T Y →
  ∀ M : ℝ, 0 ≤ M → ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ ε E x : ℝ,
  0<ε → ε≤μ → 0≤E → E≤M → |x|=Real.sqrt ε*Real.exp (-E) →
  ∀ k : ℕ, (k:ℝ)*ε≤T →
    let p := orbit D ε x (Y 0) k
    0<offB D (p.r,p.z) ∧ 0<offD D (p.r,p.z) ∧
    max |offPhysical D ε p-physical D ε p|
      |offPhysical D ε p-offPhysical D ε ⟨x,0,Y 0⟩*factor D Y ((k:ℝ)*ε)| ≤ C*Real.sqrt ε

end EoS.R4

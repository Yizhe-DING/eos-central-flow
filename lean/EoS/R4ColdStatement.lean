module

public import EoS.R4Statement

@[expose] public section
noncomputable section
namespace EoS.R4
open Set

/-- The extra cubic term removes the sign-changing linear defect of the
instantaneous oscillator energy. All coordinates in this formula are physical. -/
def coldEnergy (D : Data) (shift ε : ℝ) (p : Point) :=
  let b := -normalH D p.z / slope D p.z
  let c := 3*D.φ (0,p.z)
  p.r^2/2+p.x^2/4-ε*b*Real.log (|p.x|/Real.sqrt ε)
    -c*p.x*(ε*b-p.x^2/2)/2+shift*ε

def coldRadius (D : Data) (shift ε : ℝ) (p : Point) := Real.sqrt (coldEnergy D shift ε p)

/-- A local energy estimate. No orbit, step count, or accumulated error occurs.
The negative normal increment pays for the occasionally large x² in the energy
and tangential Taylor bounds. -/
def ColdLocalStatement : Prop := ∀ D T Y, 0 ≤ T → Flow D T Y →
  ∃ L ρ shift : ℝ, 1 ≤ L ∧ 0 < ρ ∧
  (∀ ε E x : ℝ, 0<ε → ε≤1 → 0≤E → |x|=Real.sqrt ε*Real.exp (-E) →
    coldRadius D shift ε ⟨x,0,Y 0⟩ ≤ L*Real.sqrt (ε*(1+E))) ∧
  ∀ ε t : ℝ, 0<ε → ε ≤ 1/L → 0 ≤ t → t+ε ≤ T →
  ∀ p : Point, p.x ≠ 0 → |p.r|+|p.x|+|p.z-Y t| ≤ ρ →
    let q := gd D ε p
    let W := coldRadius D shift ε p
    let V := coldRadius D shift ε q
    q.x ≠ 0 ∧ |q.r| ≤ L ∧ |q.r|+|q.x| ≤ L*V ∧
    q.r-p.r ≤ L*ε-p.x^2/L ∧ V ≤ (1+L*(ε+p.x^2))*W ∧
    |q.z-Y (t+ε)| ≤ (1+L*ε)*|p.z-Y t| + L*(ε+p.x^2)*W

def ColdTrackingImplication : Prop := ColdLocalStatement → TrackingStatement

end EoS.R4

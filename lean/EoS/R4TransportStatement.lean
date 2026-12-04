module

public import EoS.R4Statement

@[expose] public section
noncomputable section
namespace EoS.R4
open Set

def obs (D : Data) (ε : ℝ) (p : Point) : Plane := (p.z, physical D ε p)
def rhs (D : Data) (q : Plane) : Plane := (speed D q.1, kappa D q.1*q.2)
def refPath (D : Data) (Y : ℝ → ℝ) (E t : ℝ) : Plane :=
  (Y t, physical D 1 ⟨Real.exp (-E),0,Y 0⟩ * factor D Y t)

/-- A local truncation estimate at an arbitrary point of a tube.
There is no discrete trajectory, step count, or accumulated error in this statement.
The corrected action may depend on the step size and the signed physical point.
The last two estimates are the ordinary Euler truncation and local Lipschitz bounds
for the smooth reference ODE. Both are stated here to specify the constants. -/
def CompactJet : Prop := ∀ (D : Data) T Y, 0 ≤ T → Flow D T Y →
  ∀ M : ℝ, 0 ≤ M → ∃ L ρ : ℝ, 1 ≤ L ∧ 0 < ρ ∧
  ∃ J : ℝ → Point → ℝ, ∀ δ E t : ℝ, 0 < δ → δ ≤ 1/L → 0 ≤ E → E ≤ M →
    0 ≤ t → t+δ^2 ≤ T → ∀ p : Point, p.x ≠ 0 →
    |p.r| + ‖obs D (δ^2) p - refPath D Y E t‖ ≤ ρ →
    let q := gd D (δ^2) p
    let P : Plane := (p.z,J δ p)
    let Q : Plane := (q.z,J δ q)
    let W := refPath D Y E t
    let V := refPath D Y E (t+δ^2)
    q.x ≠ 0 ∧
    ‖obs D (δ^2) p-P‖+|p.r| ≤ L*δ ∧
    ‖obs D (δ^2) q-Q‖+|q.r| ≤ L*δ ∧
    ‖Q-P-δ^2 • rhs D P‖ ≤ L*δ^3 ∧
    ‖V-W-δ^2 • rhs D W‖ ≤ L*δ^3 ∧
    ‖rhs D P-rhs D W‖ ≤ L*‖P-W‖

def ConditionalDriftStatement : Prop := CompactJet → DriftStatement

end EoS.R4

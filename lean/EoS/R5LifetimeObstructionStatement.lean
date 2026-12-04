module

public import EoS.R5SeedObstructionStatement
public import EoS.R3ActionStatement

@[expose] public section
noncomputable section
namespace EoS.R5.LifetimeObstruction

open EoS.R5.SeedObstruction (Point dx dy)

def s (y : ℝ) := 2+y+y^2/2
def g (p : Point) := s p.2*p.1^2/2
def h (p : Point) := -p.2/2
def loss (ε : ℝ) (p : Point) := g p + ε*h p
def gd (ε : ℝ) (p : Point) : Point := (p.1-dx (loss ε) p, p.2-dy (loss ε) p)
def sharp (y : ℝ) := dx (dx g) (0,y)
def valleyH (y : ℝ) := h (0,y)
def d (y : ℝ) := (deriv sharp y)^2
def b (y : ℝ) := -deriv sharp y * deriv valleyH y
def sigmaSq (y : ℝ) := 2*b y/d y
def field (y : ℝ) := -deriv valleyH y - sigmaSq y * deriv sharp y/2
def phi (y : ℝ) := dx (dx (dx g)) (0,y)/6
def psi (y : ℝ) := dx (dx (dx (dx g))) (0,y)/24

/-- In one valley dimension the Hessian along the unit sharpness normal is
the second derivative, and there are no stable normal modes. -/
def kappa (y : ℝ) :=
  sigmaSq y * (d y - deriv (deriv sharp) y/2 + 8*psi y - 18*(phi y)^2) -
  deriv (deriv valleyH) y + field y * deriv (fun v => Real.log |deriv sharp v|) y

def seed (ε E : ℝ) : Point := (Real.sqrt ε * Real.exp (-E),0)
def orbit (ε E : ℝ) (k : ℕ) : Point := (gd ε)^[k] (seed ε E)
def cyclePoint (ε : ℝ) (k : ℕ) : Point := ((-1:ℝ)^k * Real.sqrt ε,0)

/-- The first-order displacement of the normal center vanishes because
`dx h (0,y) = 0`. The energy and area below are the R3 oscillator at entry. -/
def initialEnergy (ε E : ℝ) :=
  let p := seed ε E
  let u := (sharp p.2-2)/Real.sqrt ε
  let ℓ := Real.log (|p.1|/Real.sqrt ε)
  u^2/2 + R3.Action.V (b p.2) (d p.2) ℓ
def initialArea (ε E : ℝ) := R3.Action.area (b 0) (d 0) (initialEnergy ε E)

def GeometryStatement : Prop :=
  (∀ p : Point, AnalyticAt ℝ g p ∧ AnalyticAt ℝ h p ∧
    0 ≤ g p ∧ (g p = 0 ↔ p.1 = 0)) ∧
  (∀ y : ℝ, dx g (0,y) = 0 ∧ dy g (0,y) = 0 ∧ dx (dy g) (0,y) = 0 ∧
    dy (dx g) (0,y) = 0 ∧ dy (dy g) (0,y) = 0 ∧ sharp y = s y ∧
    3/2 ≤ sharp y ∧ dx h (0,y) = 0) ∧
  sharp 0 = 2 ∧ deriv sharp 0 = 1 ∧ deriv (deriv sharp) 0 = 1 ∧
  b 0 = 1/2 ∧ d 0 = 1 ∧ sigmaSq 0 = 1 ∧ phi 0 = 0 ∧ psi 0 = 0 ∧
  field 0 = 0 ∧ kappa 0 = 1/2 ∧
  (∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0:ℝ)) (field 0) t) ∧
  R3.Action.V (b 0) (d 0) 0 = 1/4 ∧
  (∀ ℓ : ℝ, 1/4 ≤ R3.Action.V (b 0) (d 0) ℓ)

/-- The normalized amplitude equals one and the oscillation area is zero.
Both phases of the true GD orbit stay exactly at distance √ε from the
stationary central solution for arbitrarily many iterates. -/
def ExactCycleStatement : Prop := ∀ ε : ℝ, 0 < ε →
  seed ε 0 = (Real.sqrt ε,0) ∧ initialEnergy ε 0 = 1/4 ∧ initialArea ε 0 = 0 ∧
  ∀ k : ℕ, orbit ε 0 k = cyclePoint ε k ∧
    |(orbit ε 0 k).1| + |(orbit ε 0 k).2| = Real.sqrt ε

/-- Even after excluding the exact cycle, every finite horizon admits strictly
positive-area initial data whose GD iterates lie within any prescribed extra
tube radius around the two phases. E and the initial area can both be made
arbitrarily small; the seed may depend on the horizon. -/
def FiniteHorizonStatement : Prop := ∀ ε η α : ℝ, 0 < ε → 0 < η → 0 < α → ∀ N : ℕ,
  ∃ E : ℝ, 0 < E ∧ E < α ∧ 0 < (seed ε E).1 ∧ (seed ε E).1 < Real.sqrt ε ∧
    initialEnergy ε E = E/2 + Real.exp (-2*E)/4 ∧ 1/4 < initialEnergy ε E ∧
    0 < initialArea ε E ∧ initialArea ε E < α ∧
    ∀ k : ℕ, k ≤ N →
      |(orbit ε E k).1 - (cyclePoint ε k).1| + |(orbit ε E k).2| < η

end EoS.R5.LifetimeObstruction

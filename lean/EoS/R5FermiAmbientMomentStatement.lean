module

public import EoS.R5LifetimeObstructionStatement

/- Target: test the full ambient second moment about the prescribed moving
   center in R5-03 §5. This statement concerns its independent tangent component. -/
@[expose] public section
noncomputable section

namespace EoS.R5.FermiAmbientMoment

abbrev Point := (ℝ × ℝ) × ℝ

/-- Cartesian coordinates are normal amplitude, sharpness coordinate, and
an independent valley direction with unit center velocity. -/
def loss (ε : ℝ) (p : Point) :=
  LifetimeObstruction.g p.1 + ε * (LifetimeObstruction.h p.1 - p.2)

def gd (ε : ℝ) (p : Point) : Point :=
  ((p.1.1 - deriv (fun x => loss ε ((x,p.1.2),p.2)) p.1.1,
    p.1.2 - deriv (fun y => loss ε ((p.1.1,y),p.2)) p.1.2),
    p.2 - deriv (fun z => loss ε (p.1,z)) p.2)

def center (t : ℝ) : Point := ((0,0),t)
def projectedField (y z : ℝ) : ℝ × ℝ :=
  (LifetimeObstruction.field y, -deriv (fun t => LifetimeObstruction.h (0,y)-t) z)
def normalAxis : Point := ((1,0),0)
def prediction := LifetimeObstruction.sigmaSq 0 * normalAxis.2 ^ 2
def seed (ε : ℝ) : Point := ((Real.sqrt ε,0),Real.sqrt ε)
def orbit (ε : ℝ) (k : ℕ) := (gd ε)^[k] (seed ε)

/-- There are no stable normal directions. The normal derivative of the tilt
vanishes on the valley; include it to measure the prescribed shifted seed. -/
def Entry (ε E : ℝ) (p : Point) : Prop :=
  Real.sqrt (p.1.2^2 + p.2^2) ≤ Real.sqrt ε ∧
  |p.1.1 + ε * EoS.R5.SeedObstruction.dx LifetimeObstruction.h (0,p.1.2) /
      LifetimeObstruction.sharp p.1.2| = Real.sqrt ε * Real.exp (-E)

def moment (ε : ℝ) (k L : ℕ) :=
  (∑ j ∈ Finset.range L,
    ((orbit ε (k+j)).2 - (center (((k+j : ℕ) : ℝ)*ε)).2)^2) / ((L : ℝ)*ε)

/-- The bilinear covariance test in the translating unit tangent direction.
Use a bounded-depth entry, the true Cartesian gradient and every sliding window.
The last clause directly contradicts any uniform bound with the long-window rate. -/
def AmbientMomentStatement : Prop :=
  LifetimeObstruction.GeometryStatement ∧
  (∀ ε p, gd ε p = (LifetimeObstruction.gd ε p.1,p.2+ε)) ∧
  (∀ t, HasDerivAt (fun r : ℝ => ((center r).1.2,(center r).2)) (projectedField 0 t) t) ∧
  prediction = 0 ∧
  (∀ ε, 0 < ε → Entry ε 0 (seed ε) ∧
    (∀ k : ℕ, orbit ε k = (LifetimeObstruction.cyclePoint ε k,(k:ℝ)*ε+Real.sqrt ε)) ∧
    ∀ k L : ℕ, 0 < L → moment ε k L = 1) ∧
  ∀ C μ : ℝ, 0 < C → 0 < μ → ∃ ε : ℝ, ∃ L : ℕ,
    0 < ε ∧ ε ≤ μ ∧ 0 < L ∧ (L:ℝ)*ε ≤ 1 ∧
    C*(Real.sqrt ε + 1/((L:ℝ)*Real.sqrt ε) + (L:ℝ)*ε) < |moment ε 0 L - prediction|

end EoS.R5.FermiAmbientMoment

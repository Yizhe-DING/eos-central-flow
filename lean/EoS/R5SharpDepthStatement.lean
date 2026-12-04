module

public import EoS.R5GlobalSeedStatement

@[expose] public section
noncomputable section

namespace EoS.R5.SharpDepth

open EoS.R5.SeedObstruction (Point dx dy branch central)

/-- A fixed analytic tilt on the original globally nonnegative polynomial valley. -/
def h (p : Point) : ℝ := 2*GlobalSeed.h p

def loss (ε : ℝ) (p : Point) : ℝ := GlobalSeed.g p + ε*h p

def gd (ε : ℝ) (p : Point) : Point := (p.1-dx (loss ε) p, p.2-dy (loss ε) p)

def center (ε y : ℝ) : ℝ := -ε*dx h (0,y)/GlobalSeed.sharp y

def valleyH (y : ℝ) := h (0,y)

def sigmaSq (y : ℝ) := -2*deriv GlobalSeed.sharp y*deriv valleyH y/(deriv GlobalSeed.sharp y)^2

def speed (y : ℝ) := -deriv valleyH y-sigmaSq y*deriv GlobalSeed.sharp y/2

def orbit (ε : ℝ) (k : ℕ) : Point := (gd ε)^[k] (branch (2*ε),0)

def depth (ε : ℝ) : ℝ := (3/2)*Real.log (1/ε)+Real.log ((1+2*ε)/4)

/-- Explicit transfer of the global Morse–Bott geometry, actual GD and
stationary center flow to one fixed loss with twice the old tilt. -/
def GeometryStatement : Prop :=
  GlobalSeed.GeometryStatement ∧ (∀ p : Point, AnalyticAt ℝ h p) ∧
  (∀ (ε : ℝ) (p : Point), gd ε p = GlobalSeed.gd (2*ε) p) ∧
  (∀ (ε : ℝ) (k : ℕ), orbit ε k = GlobalSeed.orbit (2*ε) k) ∧
  (∀ y : ℝ, dx h (0,y) = -2*GlobalSeed.s y ∧ ∀ ε : ℝ, center ε y = 2*ε) ∧
  deriv valleyH 0 = -2 ∧ sigmaSq 0 = 4 ∧
  (∀ t : ℝ, HasDerivAt (fun τ => (central τ).2) (speed (central t).2) t)

/-- The unscaled negative endpoint seed misses its invariant branch. The
scaled branch has its own exact normalized logarithmic depth. -/
def IdentitiesStatement : Prop := ∀ ε : ℝ, 0 < ε →
  |(ε-ε^2)-branch ε| = ε^3/(1+ε) ∧
  Real.log (Real.sqrt ε / |branch ε-GlobalSeed.center ε 0|) =
    (3/2)*Real.log (1/ε)+Real.log (1+ε) ∧
  |branch (2*ε)-center ε 0| = 4*ε^2/(1+2*ε) ∧
  Real.log (Real.sqrt ε / |branch (2*ε)-center ε 0|) = depth ε

/-- At the closed coefficient 3/2, a genuine invariant-branch seed satisfies
every smallness and entrance requirement and violates the fixed-horizon bound. -/
def EndpointStatement : Prop := ∀ C μ : ℝ, 0 < C → 0 < μ →
  ∃ (ε E : ℝ) (k : ℕ), 0 < ε ∧ ε < μ ∧ E = depth ε ∧ 0 ≤ E ∧
    E ≤ (3/2)*Real.log (1/ε) ∧ ε*(1+E) < μ ∧
    |(orbit ε 0).1-center ε 0| = Real.sqrt ε * Real.exp (-E) ∧
    (k:ℝ)*ε = 1 ∧ C*Real.sqrt (ε*(1+E)) < |(orbit ε k).2-(central ((k:ℝ)*ε)).2|

end EoS.R5.SharpDepth

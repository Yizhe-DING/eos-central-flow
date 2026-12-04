module

public import EoS.R5SeedObstructionStatement

@[expose] public section
noncomputable section

namespace EoS.R5.GlobalSeed

open EoS.R5.SeedObstruction (Point dx dy branch central)

/-- Everywhere positive transverse coefficient of a polynomial on the whole plane. -/
def s (y : ℝ) : ℝ := 2+y+y^2

def g (p : Point) : ℝ := s p.2*p.1^2/2

def h (p : Point) : ℝ := -p.2+s p.2*(-p.1+p.1^2/2)

def loss (ε : ℝ) (p : Point) : ℝ := g p+ε*h p

def gd (ε : ℝ) (p : Point) : Point := (p.1-dx (loss ε) p, p.2-dy (loss ε) p)

def sharp (y : ℝ) : ℝ := dx (dx g) (0,y)

def valleyH (y : ℝ) : ℝ := h (0,y)

def sigmaSq (y : ℝ) : ℝ := -2*deriv sharp y*deriv valleyH y/(deriv sharp y)^2

def speed (y : ℝ) : ℝ := -deriv valleyH y-sigmaSq y*deriv sharp y/2

def center (ε y : ℝ) : ℝ := -ε*dx h (0,y)/sharp y

def orbit (ε : ℝ) (k : ℕ) : Point := (gd ε)^[k] (branch ε,0)

/-- Global analytic Morse–Bott geometry, the actual transverse drive, and
the stationary complementary center flow through the threshold point. -/
def GeometryStatement : Prop :=
  (∀ p : Point, AnalyticAt ℝ g p ∧ AnalyticAt ℝ h p) ∧
  (∀ p : Point, 0 ≤ g p ∧ (g p = 0 ↔ p.1 = 0)) ∧
  (∀ y : ℝ, dx g (0,y) = 0 ∧ dy g (0,y) = 0 ∧
    dx (dy g) (0,y) = 0 ∧ dy (dx g) (0,y) = 0 ∧ dy (dy g) (0,y) = 0 ∧
    sharp y = s y ∧ 7/4 ≤ sharp y ∧ dx h (0,y) = -s y ∧
    (∀ ε : ℝ, center ε y = ε)) ∧
  sharp 0 = 2 ∧ deriv sharp 0 = 1 ∧ deriv valleyH 0 = -1 ∧ sigmaSq 0 = 2 ∧
  (∀ t : ℝ, central t = (0,0) ∧ HasDerivAt (fun τ => (central τ).2) (speed (central t).2) t)

/-- The invariant branch is exact at every valley point. From the threshold
its displacement dominates the affine-valley branch at every iterate. -/
def BranchStatement : Prop := ∀ ε : ℝ, 0 < ε →
  (∀ y : ℝ, gd ε (branch ε,y) =
     (branch ε,y+ε+ε^2*(1+2*y)/(2*(1+ε)))) ∧
  (∀ k : ℕ, (orbit ε k).1 = branch ε ∧
    (k:ℝ)*(ε+ε^2/(2*(1+ε))) ≤ (orbit ε k).2) ∧
  |branch ε-center ε 0| = ε^2/(1+ε)

/-- Failure of the proposed uniform cold-seed bound by fixed slow time one,
on the globally nonnegative analytic loss and its jointly realized orbit. -/
def TrackingObstruction : Prop := ∀ C μ : ℝ, 0 < C → 0 < μ →
  ∃ (ε E : ℝ) (k : ℕ), 0 < ε ∧ ε < μ ∧ 0 ≤ E ∧ ε*(1+E) < μ ∧
    |(orbit ε 0).1-center ε 0| = Real.sqrt ε * Real.exp (-E) ∧
    (k:ℝ)*ε = 1 ∧
    C*Real.sqrt (ε*(1+E)) < |(orbit ε k).2-(central ((k:ℝ)*ε)).2|

end EoS.R5.GlobalSeed

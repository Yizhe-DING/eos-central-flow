module

public import EoS.R5GlobalSeedStatement

@[expose] public section
noncomputable section

namespace EoS.R5.StableSeed

/-- Cartesian coordinates (critical normal x, stable normal w, valley y). -/
abbrev Point := ℝ × ℝ × ℝ

def g (p : Point) : ℝ :=
  ((GlobalSeed.s p.2.2-1)*(p.1-p.2.1^2)^2+p.1^2+p.2.1^2)/2

def h (p : Point) : ℝ := -p.2.2

def loss (ε : ℝ) (p : Point) : ℝ := g p+ε*h p

def dx (f : Point → ℝ) (p : Point) : ℝ := deriv (fun z => f (z,p.2.1,p.2.2)) p.1
def dw (f : Point → ℝ) (p : Point) : ℝ := deriv (fun z => f (p.1,z,p.2.2)) p.2.1
def dy (f : Point → ℝ) (p : Point) : ℝ := deriv (fun z => f (p.1,p.2.1,z)) p.2.2

def gd (ε : ℝ) (p : Point) : Point :=
  (p.1-dx (loss ε) p,p.2.1-dw (loss ε) p,p.2.2-dy (loss ε) p)

def sharp (y : ℝ) : ℝ := dx (dx g) (0,0,y)
def valleyH (y : ℝ) : ℝ := h (0,0,y)
def center (ε y : ℝ) : ℝ := -ε*dx h (0,0,y)/sharp y
def sigmaSq (y : ℝ) : ℝ := -2*deriv sharp y*deriv valleyH y/(deriv sharp y)^2
def speed (y : ℝ) : ℝ := -deriv valleyH y-sigmaSq y*deriv sharp y/2
def central (_ : ℝ) : Point := (0,0,0)

def orbit (ε : ℝ) (k : ℕ) : Point := (gd ε)^[k] (ε,Real.sqrt ε,0)
def depth (ε : ℝ) : ℝ := (1/2)*Real.log (1/ε)

/-- The entire zero set is the straight valley. Its actual Hessian is
diag(s(y),1,0) in Cartesian coordinates and the tilt has no normal drive. -/
def GeometryStatement : Prop :=
  (∀ p : Point, AnalyticAt ℝ g p ∧ AnalyticAt ℝ h p) ∧
  (∀ p : Point, 0 ≤ g p ∧ (g p = 0 ↔ p.1 = 0 ∧ p.2.1 = 0)) ∧
  (∀ y : ℝ, let p : Point := (0,0,y)
    dx g p = 0 ∧ dw g p = 0 ∧ dy g p = 0 ∧
    sharp y = GlobalSeed.s y ∧ 7/4 ≤ sharp y ∧ dw (dw g) p = 1 ∧
    dx (dw g) p = 0 ∧ dw (dx g) p = 0 ∧ dx (dy g) p = 0 ∧
    dy (dx g) p = 0 ∧ dw (dy g) p = 0 ∧ dy (dw g) p = 0 ∧ dy (dy g) p = 0 ∧
    dx h p = 0 ∧ dw h p = 0 ∧ (∀ ε : ℝ, center ε y = 0)) ∧
  sharp 0 = 2 ∧ deriv sharp 0 = 1 ∧ deriv valleyH 0 = -1 ∧ sigmaSq 0 = 2 ∧
  (∀ t : ℝ, HasDerivAt (fun τ => (central τ).2.2) (speed (central t).2.2) t)

/-- Every point x=w² loses both normal components in one step. The specified
nonzero entrance on that surface then drifts exactly at speed one. -/
def OrbitStatement : Prop :=
  (∀ ε w y : ℝ, gd ε (w^2,w,y) = (0,0,y+ε)) ∧
  ∀ ε : ℝ, 0 < ε → orbit ε 0 = (ε,Real.sqrt ε,0) ∧
    ∀ k : ℕ, 1 ≤ k → orbit ε k = (0,0,(k:ℝ)*ε)

/-- The critical depth obeys the proposed bound with θ=1. A stable entrance
of size √ε nevertheless violates tracking at the fixed slow time one. -/
def TrackingObstruction : Prop := ∀ C μ : ℝ, 0 < C → 0 < μ →
  ∃ (ε E : ℝ) (k : ℕ), 0 < ε ∧ ε < μ ∧ E = depth ε ∧ 0 ≤ E ∧
    E ≤ Real.log (1/ε) ∧ ε*(1+E) < μ ∧
    |(orbit ε 0).1-center ε 0| = Real.sqrt ε * Real.exp (-E) ∧
    |(orbit ε 0).2.1| = Real.sqrt ε ∧ (orbit ε 0).2.2 = 0 ∧
    (k:ℝ)*ε = 1 ∧ C*Real.sqrt (ε*(1+E)) < |(orbit ε k).2.2-(central ((k:ℝ)*ε)).2.2|

end EoS.R5.StableSeed

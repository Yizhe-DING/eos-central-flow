module

public import EoS.R4Statement

@[expose] public section
noncomputable section
namespace EoS.R5.SeedObstruction

open scoped ContDiff

abbrev Point := ℝ × ℝ

def g (p : Point) : ℝ := (2+p.2)*p.1^2/2

def h (p : Point) : ℝ := -p.2 + (2+p.2)*(-p.1+p.1^2/2)

def loss (ε : ℝ) (p : Point) : ℝ := g p + ε*h p

def dx (f : Point → ℝ) (p : Point) : ℝ := deriv (fun x => f (x,p.2)) p.1

def dy (f : Point → ℝ) (p : Point) : ℝ := deriv (fun y => f (p.1,y)) p.2

/-- Unit-step Euclidean gradient descent in the ambient orthonormal coordinates. -/
def gd (ε : ℝ) (p : Point) : Point := (p.1-dx (loss ε) p, p.2-dy (loss ε) p)

/-- The nonzero normal Hessian eigenvalue along the flat valley x=0. -/
def sharp (y : ℝ) : ℝ := dx (dx g) (0,y)

def valleyH (y : ℝ) : ℝ := h (0,y)

def sigmaSq (y : ℝ) : ℝ := -2*deriv sharp y*deriv valleyH y/(deriv sharp y)^2

def speed (y : ℝ) : ℝ := -deriv valleyH y - sigmaSq y * deriv sharp y / 2

def central (_ : ℝ) : Point := (0,0)

/-- The seed center specified to first order in TASK-R5 §1.2. -/
def center (ε y : ℝ) : ℝ := -ε*dx h (0,y)/sharp y

def branch (ε : ℝ) : ℝ := ε/(1+ε)

def orbit (ε : ℝ) (k : ℕ) : Point := (gd ε)^[k] (branch ε, 0)

/-- Polynomial Morse–Bott valley, simple transverse crossing, positive
complementarity, stationary projected flow, and its actual first-order center. -/
def GeometryStatement : Prop :=
  ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧
  (∀ y : ℝ, |y| < 1 →
    g (0,y) = 0 ∧ dx g (0,y) = 0 ∧ dy g (0,y) = 0 ∧
    dx (dy g) (0,y) = 0 ∧ dy (dx g) (0,y) = 0 ∧ dy (dy g) (0,y) = 0 ∧
    sharp y = 2+y ∧ 0 < sharp y ∧
    (∀ x : ℝ, x ≠ 0 → 0 < g (x,y)) ∧ (∀ ε : ℝ, center ε y = ε)) ∧
  sharp 0 = 2 ∧ deriv sharp 0 = 1 ∧ deriv valleyH 0 = -1 ∧ sigmaSq 0 = 2 ∧
  (∀ t : ℝ, central t = (0,0) ∧ HasDerivAt (fun τ => (central τ).2) (speed (central t).2) t)

/-- Exact invariant branch under the actual gradient of the polynomial loss. -/
def BranchStatement : Prop := ∀ ε : ℝ, 0 < ε →
  (∀ y : ℝ, gd ε (branch ε,y) = (branch ε, y+ε+ε^2/(2*(1+ε)))) ∧
  (∀ k : ℕ, orbit ε k = (branch ε, (k:ℝ)*(ε+ε^2/(2*(1+ε))))) ∧
  |branch ε-center ε 0| = ε^2/(1+ε)

/-- For every proposed constant and every smallness threshold, an actual
orbit leaves the prescribed tube by slow time one. The distance in the
valley coordinate alone exceeds the claimed ambient error bound. -/
def TrackingObstruction : Prop := ∀ C μ : ℝ, 0 < C → 0 < μ →
  ∃ (ε E : ℝ) (k : ℕ), 0 < ε ∧ ε < μ ∧ 0 ≤ E ∧ ε*(1+E) < μ ∧
    |(orbit ε 0).1-center ε 0| = Real.sqrt ε * Real.exp (-E) ∧
    (k:ℝ)*ε = 1 ∧
    C*Real.sqrt (ε*(1+E)) < |(orbit ε k).2-(central ((k:ℝ)*ε)).2|

end EoS.R5.SeedObstruction

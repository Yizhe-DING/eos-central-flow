module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

/- Target: test the full-tube P bound on the intrinsically curved unit sphere
   times a zero fourth coordinate, for every normal frame at the tested point.
   A radial stable displacement t and ε=t² lie outside the stable entry cone. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiShape

open Filter
open scoped Topology

abbrev Point := (ℝ × ℝ) × (ℝ × ℝ)
def radius (p : Point) := Real.sqrt (p.1.1^2+p.1.2^2+p.2.1^2)
def loss (ε : ℝ) (p : Point) :=
  ((radius p-1)^2+(2+p.1.1/radius p)*p.2.2^2)/2 +
    ε*(-p.1.1/2-p.1.2)
def gd (ε : ℝ) (p : Point) : Point :=
  ((p.1.1 - deriv (fun v => loss ε ((v,p.1.2),p.2)) p.1.1,
    p.1.2 - deriv (fun v => loss ε ((p.1.1,v),p.2)) p.1.2),
   (p.2.1 - deriv (fun v => loss ε (p.1,(v,p.2.2))) p.2.1,
    p.2.2 - deriv (fun v => loss ε (p.1,(p.2.1,v))) p.2.2))

/-- The positive hemisphere uses (u,v)=(n₁,n₂). The two orthogonal unit
normals are the radial direction in the first three coordinates and e₄. -/
def fermi (u v w x : ℝ) : Point :=
  (((1+w)*u,(1+w)*v),((1+w)*Real.sqrt (1-u^2-v^2),x))
def fiberLoss (ε u v w x : ℝ) :=
  (w^2+(2+u)*x^2)/2+ε*(1+w)*(-u/2-v)
def readV (p : Point) := p.1.2 / radius p
def seed (t : ℝ) := fermi 0 0 t 0

/-- Fixed unit fiber representing the radial displacement at the north pole,
expressed in the radial/e₄ basis along the v-axis. Every smooth normal
gauge yields such a pair, including orientation-reversing frames. -/
def Gauge (a b : ℝ → ℝ) : Prop :=
  DifferentiableAt ℝ a 0 ∧ DifferentiableAt ℝ b 0 ∧ a 0 = 1 ∧ b 0 = 0 ∧
  ∀ᶠ v in 𝓝 (0:ℝ), (a v)^2 + (b v)^2 = 1

/-- The inverse induced metric at the north pole is the identity. -/
def eulerV (t : ℝ) (a b : ℝ → ℝ) :=
  -deriv (fun v => loss (t^2) (fermi 0 v (t*a v) (t*b v))) 0
def residual (t : ℝ) (a b : ℝ → ℝ) :=
  readV (gd (t^2) (seed t)) - eulerV t a b

def ShapeStatement : Prop :=
  (∀ ε u v w x : ℝ, u^2+v^2 < 1 → 0 < 1+w →
    radius (fermi u v w x) = 1+w ∧ readV (fermi u v w x) = v ∧
    loss ε (fermi u v w x) = fiberLoss ε u v w x) ∧
  (∀ t : ℝ, 0 < t →
    gd (t^2) (seed t) = ((t^2/2,t^2),(1,0)) ∧
    readV (gd (t^2) (seed t)) = t^2/Real.sqrt (1+5*t^4/4)) ∧
  ∀ a b, Gauge a b →
    (∀ t : ℝ, 0 < t → eulerV t a b = t^2*(1+t) ∧ residual t a b ≤ -t^3) ∧
    ∀ C μ : ℝ, 0 < C → 0 < μ → ∃ t : ℝ,
      0 < t ∧ t < μ ∧ C*(t^2+t^2)^2 < |residual t a b|

end EoS.R5.FermiShape

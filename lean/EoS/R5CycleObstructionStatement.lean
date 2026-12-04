module

public import EoS.R5GlobalSeedStatement

@[expose] public section
noncomputable section

namespace EoS.R5.CycleObstruction

/-- One normal coordinate x and two valley coordinates y, z. -/
abbrev Point := ℝ × ℝ × ℝ

def quartic (c z : ℝ) := c + Real.exp z

def g (c : ℝ) (p : Point) :=
  GlobalSeed.s p.2.1 * p.1^2 / 2 + quartic c p.2.2 * p.1^4 + 2*p.1^6

def h (p : Point) := -p.2.1

def dx (f : Point → ℝ) (p : Point) := deriv (fun u => f (u,p.2.1,p.2.2)) p.1
def dy (f : Point → ℝ) (p : Point) := deriv (fun u => f (p.1,u,p.2.2)) p.2.1
def dz (f : Point → ℝ) (p : Point) := deriv (fun u => f (p.1,p.2.1,u)) p.2.2

def gd (c ε : ℝ) (p : Point) : Point :=
  let f := fun u => g c u + ε*h u
  (p.1-dx f p, p.2.1-dy f p, p.2.2-dz f p)

def sharp (c y z : ℝ) := dx (dx (g c)) (0,y,z)
def phi (c z : ℝ) := dx (dx (dx (g c))) (0,0,z) / 6
def psi (c z : ℝ) := dx (dx (dx (dx (g c)))) (0,0,z) / 24
def σ (c z : ℝ) :=
  -2 * deriv (fun y => sharp c y z) 0 * dy h (0,0,z) /
    (deriv (fun y => sharp c y z) 0)^2

/-- Components of the projected field on the regular critical sheet y=0. -/
def field (c z : ℝ) : ℝ × ℝ :=
  (-dy h (0,0,z) - σ c z/2 * deriv (fun y => sharp c y z) 0,
   -dz h (0,0,z) - σ c z/2 * deriv (fun t => sharp c 0 t) z)

/-- At y=0 the normal to the critical sheet within V is the y axis.
There are no stable normal modes. The transport term is evaluated along the sheet. -/
def kappa (c z : ℝ) :=
  let a := fun t => |deriv (fun y => sharp c y t) 0|
  σ c z * ((a z)^2 - deriv (deriv (fun y => sharp c y z)) 0 / 2 +
    8*psi c z - 18*(phi c z)^2) - dy (dy h) (0,0,z) +
    (field c z).2 * deriv (fun t => Real.log (a t)) z

def GeometryStatement : Prop := ∀ c : ℝ, c=0 ∨ c=(-2) →
  (∀ p, AnalyticAt ℝ (g c) p ∧ AnalyticAt ℝ h p ∧
    0 ≤ g c p ∧ (g c p = 0 ↔ p.1 = 0)) ∧
  (∀ y z, dx (g c) (0,y,z) = 0 ∧ dy (g c) (0,y,z) = 0 ∧ dz (g c) (0,y,z) = 0 ∧
    sharp c y z = GlobalSeed.s y ∧ 7/4 ≤ sharp c y z) ∧
  (∀ z, sharp c 0 z = 2 ∧ deriv (fun y => sharp c y z) 0 = 1 ∧ σ c z = 2 ∧
    field c z = (0,0) ∧ phi c z = 0 ∧ psi c z = quartic c z ∧ kappa c z = 16*quartic c z) ∧
  (c=0 → 0 < kappa c 0) ∧ (c=(-2) → kappa c 0 < 0)

def NoCycleStatement : Prop := ∀ c ε : ℝ, 0 < ε → ∀ p : Point,
  (gd c ε p).2.2 = p.2.2 - Real.exp p.2.2 * p.1^4 ∧
  (p.1 = 0 → gd c ε p = (0,p.2.1+ε,p.2.2)) ∧
  gd c ε (gd c ε p) ≠ p

end EoS.R5.CycleObstruction

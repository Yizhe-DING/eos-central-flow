module

public import EoS.R3ActionStatement
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
namespace EoS.R4
open Set
open scoped ContDiff
abbrev Point := Sliding.Point
abbrev Plane := ℝ × ℝ

/-- All five coefficient functions are independent. Smoothness gives uniform jet
bounds on each compact tube. Strict complementarity is local to the path. -/
structure Data where
  s : Plane → ℝ
  φ : Plane → ℝ
  ψ : Plane → ℝ
  B : ℝ × Plane → ℝ
  h : Plane → ℝ
  smoothS : ContDiff ℝ ∞ s
  smoothPhi : ContDiff ℝ ∞ φ
  smoothPsi : ContDiff ℝ ∞ ψ
  smoothB : ContDiff ℝ ∞ B
  smoothH : ContDiff ℝ ∞ h
  sheet : ∀ z, s (0,z) = 2
  slopeBounds : ∃ a b : ℝ, 0 < a ∧ ∀ z, a ≤ deriv (fun r => s (r,z)) 0 ∧
    deriv (fun r => s (r,z)) 0 ≤ b

def slope (D : Data) (z : ℝ) := deriv (fun r => D.s (r,z)) 0
def normalH (D : Data) (z : ℝ) := deriv (fun r => D.h (r,z)) 0
def rr (f : Plane → ℝ) (z : ℝ) := deriv (deriv (fun r => f (r,z))) 0
def speed (D : Data) (z : ℝ) := -deriv (fun w => D.h (0,w)) z
def kappa (D : Data) (z : ℝ) :=
  (-2*normalH D z/slope D z) *
    ((slope D z)^2 - rr D.s z/2 + 8*D.ψ (0,z) - 18*(D.φ (0,z))^2) -
    rr D.h z + speed D z * deriv (slope D) z / slope D z

def loss (D : Data) (ε x r z : ℝ) :=
  let y := (r,z)
  D.s y*x^2/2+D.φ y*x^3+D.ψ y*x^4+x^5*D.B (x,y)+ε*D.h y

def gd (D : Data) (ε : ℝ) (p : Point) : Point :=
  ⟨p.x-deriv (fun x => loss D ε x p.r p.z) p.x,
   p.r-deriv (fun r => loss D ε p.x r p.z) p.r,
   p.z-deriv (loss D ε p.x p.r) p.z⟩

def orbit (D : Data) (ε x z : ℝ) : ℕ → Point
  | 0 => ⟨x,0,z⟩
  | k+1 => gd D ε (orbit D ε x z k)

def physical (D : Data) (ε : ℝ) (p : Point) :=
  let a := slope D p.z
  let b := -a*normalH D p.z
  let l := Real.log (|p.x|/Real.sqrt ε)
  let u := (D.s (p.r,p.z)-2)/Real.sqrt ε
  R3.Action.area b (a^2) (u^2/2 + R3.Action.V b (a^2) l)

/-- Only the restriction of the solution to the specified closed horizon is used. -/
def Flow (D : Data) (T : ℝ) (Y : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivAt Y (speed D (Y t)) t ∧ normalH D (Y t) < 0

def factor (D : Data) (Y : ℝ → ℝ) (t : ℝ) :=
  Real.exp (∫ τ in (0:ℝ)..t, kappa D (Y τ))

def TrackingStatement : Prop := ∀ (D : Data) T Y, 0 ≤ T → Flow D T Y →
  ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E x : ℝ, 0 < ε → 0 ≤ E →
  ε*(1+E) ≤ μ → |x|=Real.sqrt ε*Real.exp (-E) →
  ∀ k : ℕ, (k:ℝ)*ε ≤ T →
    let p := orbit D ε x (Y 0) k
    |p.r|+|p.z-Y ((k:ℝ)*ε)| ≤ C*Real.sqrt (ε*(1+E))

def DriftStatement : Prop := ∀ (D : Data) T Y, 0 ≤ T → Flow D T Y →
  ∀ M η : ℝ, 0 ≤ M → 0 < η → ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x : ℝ,
  0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M → |x|=Real.sqrt ε*Real.exp (-E) →
  ∀ k : ℕ, (k:ℝ)*ε ≤ T →
    |physical D ε (orbit D ε x (Y 0) k) -
      physical D ε ⟨x,0,Y 0⟩ * factor D Y ((k:ℝ)*ε)| ≤ η

/-- One normal valley variable; the redundant z-coordinate is fixed at zero. -/
def OneDim (D : Data) : Prop := ∀ ε x r z, loss D ε x r z = loss D ε x r 0
def planar (D : Data) (ε : ℝ) (p : Plane) : Plane :=
  let q := gd D ε ⟨p.1,p.2,0⟩
  (q.x,q.r)
def CycleStatement : Prop := ∀ D : Data, OneDim D → normalH D 0 < 0 → ∀ M : ℝ, 0 ≤ M →
  ∃ μ : ℝ, 0 < μ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ μ →
  let T := planar D ε
  ∃ p q : Plane, p ≠ q ∧ T p=q ∧ T q=p ∧
    (let A := fderiv ℝ (T ∘ T) p
     let a := (A (1,0)).1
     let b := (A (0,1)).1
     let c := (A (1,0)).2
     let d := (A (0,1)).2
     (a+d)^2 < 4*(a*d-b*c) ∧ (kappa D 0 < 0 → a*d-b*c < 1) ∧
       (0 < kappa D 0 → 1 < a*d-b*c)) ∧
    (kappa D 0 < 0 → ∀ E x : ℝ, 0 ≤ E → E ≤ M →
      |x|=Real.sqrt ε*Real.exp (-E) →
      Filter.Tendsto (fun k : ℕ => min (dist (T^[k] (x,0)) p) (dist (T^[k] (x,0)) q))
        Filter.atTop (nhds 0))

end EoS.R4

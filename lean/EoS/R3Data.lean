module

public import EoS.SlidingGeometry

@[expose] public section
noncomputable section
namespace EoS.R3

open EoS.Sliding (Point)
open scoped ContDiff

/-- Local sharpness slope along the moving critical sheet. -/
def Good (A : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ A ∧ ∀ z, 1/2 ≤ A z ∧ A z ≤ 2 ∧ |deriv A z| ≤ 1

def sharp (A : ℝ → ℝ) (r z : ℝ) := 2 + A z*r + (A z*r)^2
def tilt (A : ℝ → ℝ) (r z : ℝ) := -z - A z*(1+z)*r
def loss (A : ℝ → ℝ) (ε x r z : ℝ) := sharp A r z*x^2/2 + ε*tilt A r z

def gd (A : ℝ → ℝ) (ε : ℝ) (p : Point) : Point :=
  ⟨p.x-deriv (fun x => loss A ε x p.r p.z) p.x,
   p.r-deriv (fun r => loss A ε p.x r p.z) p.r,
   p.z-deriv (fun z => loss A ε p.x p.r z) p.z⟩

def next (A : ℝ → ℝ) (ε : ℝ) (p : Point) : Point :=
  let a := A p.z
  let d := deriv A p.z
  let b := 1+p.z
  ⟨-(1+a*p.r+(a*p.r)^2)*p.x,
   p.r+a*(ε*b-p.x^2/2)-a^2*p.r*p.x^2,
   p.z+ε+ε*(d*b+a)*p.r-d*p.r*(1+2*a*p.r)*p.x^2/2⟩

def orbit (A : ℝ → ℝ) (ε x₀ : ℝ) : ℕ → Point
  | 0 => ⟨x₀,0,0⟩
  | k+1 => gd A ε (orbit A ε x₀ k)

/-- Physical (unscaled) corrected energy, divided by the moving tilt ratio. -/
def power (A : ℝ → ℝ) (ε : ℝ) (p : Point) : ℝ :=
  (p.r^2/2+p.x^2/4-A p.z*p.r*(ε*(1+p.z)-p.x^2/2)/2+
    A p.z*p.r^3/6)/(1+p.z) - ε/2*Real.log (p.x^2/ε)

def LocalEstimate : Prop := ∀ A, Good A → ∀ T : ℝ, 0 ≤ T → ∀ η : ℝ, 0 < η →
  ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/16 ∧ ∀ ε : ℝ, 0 < ε → ∀ p : Point,
  p.x ≠ 0 → |p.r| ≤ ρ → |p.x| ≤ ρ → ε ≤ ρ^2 → -(1/4) ≤ p.z → p.z ≤ T+1/4 →
  power A ε (next A ε p) ≤ power A ε p + η*(ε+p.x^2)*(ε+p.x^2+p.r^2)

/-- A polynomial position constant. The admissible smallness threshold may depend on T,A. -/
def trackingConstant (T : ℝ) := 100000 * (T+4)^5

def TrackingStatement : Prop := ∀ A, Good A → ∀ T : ℝ, 0 ≤ T →
  ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x₀ : ℝ, 0 < ε → 0 ≤ E →
    |x₀| = Real.sqrt ε * Real.exp (-E) → ε*(1+E) ≤ μ →
    ∀ k : ℕ, (k:ℝ)*ε ≤ T →
      |(orbit A ε x₀ k).r| + |(orbit A ε x₀ k).z-(k:ℝ)*ε| ≤
        trackingConstant T * Real.sqrt (ε*(1+E))

end EoS.R3

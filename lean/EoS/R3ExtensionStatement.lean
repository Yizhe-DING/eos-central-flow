module

public import EoS.R3Data

@[expose] public section
noncomputable section
namespace EoS.R3.Extension
open EoS.Sliding (Point)
open scoped ContDiff

/-- Smooth raw loss data. In an open tube its first four transverse jets
    coincide with the moving quadratic model. The full fifth-order remainder
    b(x) is free and can change the discrete orbit inside the tube. -/
structure Data (A : ℝ → ℝ) where
  s : ℝ → ℝ → ℝ
  φ : ℝ → ℝ → ℝ
  h : ℝ → ℝ → ℝ
  ψ : ℝ → ℝ → ℝ → ℝ
  smoothS : ContDiff ℝ ∞ (Function.uncurry s)
  smoothCubic : ContDiff ℝ ∞ (Function.uncurry φ)
  smoothTilt : ContDiff ℝ ∞ (Function.uncurry h)
  smoothQuartic : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ψ p.1.1 p.1.2 p.2)
  b : ℝ → ℝ
  smoothB : ContDiff ℝ ∞ b
  radius : ℝ
  positive : 0 < radius
  form : ∀ x r z : ℝ, |x| < radius → |r| < radius →
    s r z*x^2/2 + φ r z*x^3 + x^4*ψ x r z = sharp A r z*x^2/2 + x^5*b x
  tiltForm : ∀ r z : ℝ, |r| < radius → h r z = tilt A r z

def rawLoss {A : ℝ → ℝ} (D : Data A) (ε x r z : ℝ) :=
  D.s r z*x^2/2 + D.φ r z*x^3 + x^4*D.ψ x r z + ε*D.h r z

def rawGD {A : ℝ → ℝ} (D : Data A) (ε : ℝ) (p : Point) : Point :=
  ⟨p.x-deriv (fun u => rawLoss D ε u p.r p.z) p.x,
   p.r-deriv (fun u => rawLoss D ε p.x u p.z) p.r,
   p.z-deriv (rawLoss D ε p.x p.r) p.z⟩

def rawOrbit {A : ℝ → ℝ} (D : Data A) (ε x : ℝ) : ℕ → Point
  | 0 => ⟨x,0,0⟩
  | k+1 => rawGD D ε (rawOrbit D ε x k)

/-- From the raw loss and coefficient hypotheses, with a threshold uniform
    in the logarithmic seed energy. -/
def ExtensionStatement : Prop := ∀ A, Good A → ∀ D : Data A, ∀ T : ℝ, 0 ≤ T →
  ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x₀ : ℝ, 0 < ε → 0 ≤ E →
    |x₀| = Real.sqrt ε * Real.exp (-E) → ε*(1+E) ≤ μ →
    ∀ k : ℕ, (k:ℝ)*ε ≤ T →
      |(rawOrbit D ε x₀ k).r| + |(rawOrbit D ε x₀ k).z-(k:ℝ)*ε| ≤
        trackingConstant T * Real.sqrt (ε*(1+E))

end EoS.R3.Extension

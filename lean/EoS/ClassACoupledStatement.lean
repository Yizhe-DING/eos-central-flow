module

public import EoS.StatementsR2

@[expose] public section
noncomputable section
open scoped ContDiff
namespace EoS.Coupled
open EoS.ClassA (q budget)

/-- The quartic coefficient can depend on both the transverse coordinate and
the moving valley coordinate. All bounds are local in x and uniform in z. -/
structure Coeff where
  a : ℝ
  psi : ℝ → ℝ → ℝ
  smooth : ContDiff ℝ ∞ (Function.uncurry psi)
  cubic : |a| ≤ 1
  remainder : ∀ x z : ℝ, |x| ≤ 1 →
    |4*psi x z + x*deriv (fun v => psi v z) x| ≤ 1
  tangential : ∀ x z : ℝ, |x| ≤ 1 → |deriv (psi x) z| ≤ 1

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

def loss (D : Coeff) (ε x y z : ℝ) : ℝ :=
  (2+y)*x^2/2 + D.a*x^3/3 + x^4*D.psi x z - ε*(y+z)

def step (D : Coeff) (ε : ℝ) (p : Point) : Point :=
  ⟨p.x-deriv (fun v => loss D ε v p.y p.z) p.x,
   p.y-deriv (fun v => loss D ε p.x v p.z) p.y,
   p.z-deriv (loss D ε p.x p.y) p.z⟩

def orbit (D : Coeff) (ε : ℝ) (p : Point) : ℕ → Point
  | 0 => p
  | k+1 => step D ε (orbit D ε p k)

/-- Fixed-horizon tracking of the moving projected flow and a uniform
long-window estimate for the actual GD on the coupled loss. -/
def CoupledStatement : Prop :=
  ∀ (D : Coeff) (T M ε : ℝ) (p : Point), 0 ≤ T → 0 ≤ M → 0 < ε → p.x ≠ 0 →
    p.y^2/ε + q ε p.x + |Real.log (q ε p.x)| ≤ M →
    ε*budget T M ≤ 1/65536 →
    (∀ k : ℕ, k*ε ≤ T →
      (orbit D ε p k).x ≠ 0 ∧ |(orbit D ε p k).x| ≤ Real.sqrt (ε*budget T M) ∧
      |(orbit D ε p k).y| ≤ Real.sqrt (ε*budget T M) ∧
      |(orbit D ε p k).z-(p.z+k*ε)| ≤ T*ε*(budget T M)^2) ∧
    (∀ k L : ℕ, 0 < L → (k+L : ℕ)*ε ≤ T →
      |(∑ j ∈ Finset.range L, q ε (orbit D ε p (k+j)).x)/(L:ℝ)-2| ≤
        4*Real.sqrt (ε*budget T M)/(L*ε))

end EoS.Coupled

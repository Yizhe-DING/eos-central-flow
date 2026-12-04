module

public import EoS.Prelude

@[expose] public section
noncomputable section
open scoped ContDiff
namespace EoS.ClassA

/-- Scalar normal slope and a functional quartic coefficient. -/
structure Coeff where
  a : ℝ
  psi : ℝ → ℝ
  smooth : ContDiff ℝ ∞ psi
  cubic : |a| ≤ 1
  remainder : ∀ x : ℝ, |x| ≤ 1 → |4 * psi x + x * deriv psi x| ≤ 1

def loss (D : Coeff) (ε x y : ℝ) : ℝ :=
  (2 + y) * x^2 / 2 + D.a * x^3 / 3 + x^4 * D.psi x - ε*y

def step (D : Coeff) (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - deriv (fun v => loss D ε v p.2) p.1,
   p.2 - deriv (loss D ε p.1) p.2)

def orbit (D : Coeff) (ε x y : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x,y)
  | k + 1 => step D ε (orbit D ε x y k)

def q (ε x : ℝ) : ℝ := x^2 / ε

/-- The last summand compensates the alternating cubic term. -/
def en (a ε x y : ℝ) : ℝ :=
  10 + y^2/ε + q ε x/2 - Real.log (q ε x) + (a/2)*(q ε x-2)*x

end EoS.ClassA

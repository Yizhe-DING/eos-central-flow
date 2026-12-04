module

public import EoS.ClassACoupledStatement

@[expose] public section
noncomputable section
namespace EoS.Realization
open scoped ContDiff
open EoS.Coupled (Point)
open EoS.ClassA (q budget)

/-- A global smooth nonnegative loss with a flat set of minimizing points.
Only its expression on the open tube about the active manifold is specified. -/
structure Loss (D : Coupled.Coeff) where
  g : ℝ → ℝ → ℝ → ℝ
  smooth : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.1.2 p.2)
  nonnegative : ∀ x y z, 0 ≤ g x y z
  valley : ∀ y z, g 0 y z = 0
  localForm : ∀ x y z, |x| < 1/8 → |y| < 1/8 →
    g x y z = Coupled.loss D 0 x y z

def perturbed {D : Coupled.Coeff} (G : Loss D) (ε x y z : ℝ) : ℝ :=
  G.g x y z - ε*(y+z)

def step {D : Coupled.Coeff} (G : Loss D) (ε : ℝ) (p : Point) : Point :=
  ⟨p.x-deriv (fun v => perturbed G ε v p.y p.z) p.x,
   p.y-deriv (fun v => perturbed G ε p.x v p.z) p.y,
   p.z-deriv (perturbed G ε p.x p.y) p.z⟩

def orbit {D : Coupled.Coeff} (G : Loss D) (ε : ℝ) (p : Point) : ℕ → Point
  | 0 => p
  | k+1 => step G ε (orbit G ε p k)

/-- All observables of the finite-window orbit transfer to globally defined GD.
When the local coefficient is independent of z this includes the scalar seed law. -/
def GlobalTransferStatement : Prop :=
  ∀ (D : Coupled.Coeff) (G : Loss D) (T M ε : ℝ) (p : Point),
    0 ≤ T → 0 ≤ M → 0 < ε → p.x ≠ 0 →
    p.y^2/ε + q ε p.x + |Real.log (q ε p.x)| ≤ M →
    ε*budget T M ≤ 1/65536 →
    (∀ k : ℕ, k*ε ≤ T → orbit G ε p k = Coupled.orbit D ε p k) ∧
    (∀ S : ClassA.Coeff, D.a = S.a → (∀ x z, D.psi x z = S.psi x) →
      ∀ k : ℕ, k*ε ≤ T →
        ((orbit G ε p k).x,(orbit G ε p k).y) = ClassA.orbit S ε p.x p.y k)

end EoS.Realization

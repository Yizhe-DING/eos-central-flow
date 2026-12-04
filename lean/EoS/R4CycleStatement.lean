module

public import EoS.Statements

@[expose] public section
noncomputable section
namespace EoS.R4.Cycle

/-- All four boundary derivatives may be chosen separately. -/
def loss (A B D C ε x y : ℝ) :=
  (2 + A*y + D*y^2/2)*x^2/2 + ε*(-B*y+C*y^2/2)

def gd (A B D C ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - deriv (fun v => loss A B D C ε v p.2) p.1,
   p.2 - deriv (loss A B D C ε p.1) p.2)

def kappa (A B D C : ℝ) := (2*B/A)*(A^2-D/2)-C

/-- Trace and determinant specify the full complex conjugate spectrum of the
actual two-step Jacobian. Directions are taken in physical Cartesian coordinates. -/
def EvenCycleStatement : Prop := ∀ A B D C : ℝ, 0<A → 0<B →
  ∃ μ : ℝ, 0<μ ∧ ∀ ε : ℝ, 0<ε → ε≤μ →
  let x := Real.sqrt (ε*(2*B/A))
  let T := gd A B D C ε
  let k := kappa A B D C
  0<x ∧ T (x,0)=(-x,0) ∧ T (-x,0)=(x,0) ∧
  ∃ a b c d : ℝ, (∀ v w : ℝ,
    HasDerivAt (fun t => (T (T (x+t*v,t*w))).1) (a*v+b*w) 0 ∧
    HasDerivAt (fun t => (T (T (x+t*v,t*w))).2) (c*v+d*w) 0) ∧
    (a+d)^2 < 4*(a*d-b*c) ∧ a*d-b*c=(1+ε*k)^2 ∧ 0<1+ε*k ∧
    (k<0 → a*d-b*c<1) ∧ (0<k → 1<a*d-b*c)

end EoS.R4.Cycle

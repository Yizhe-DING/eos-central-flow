module

public import EoS.TwoModeData

@[expose] public section
noncomputable section
namespace EoS.R3.DoubleEntry
open EoS.TwoModeData

abbrev State := Normal × Valley

def L (ε : ℝ) (x : Normal) (y : Valley) := g x y+ε*h y

/-- All five coordinates are differentiated in the actual R1 polynomial loss. -/
def step (ε : ℝ) (p : State) : State :=
  let x := p.1
  let y := p.2
  ((x.1-deriv (fun u => L ε (u,x.2) y) x.1,
    x.2-deriv (fun u => L ε (x.1,u) y) x.2),
    y.1-deriv (fun u => L ε x (u,y.2.1,y.2.2)) y.1,
    y.2.1-deriv (fun u => L ε x (y.1,u,y.2.2)) y.2.1,
    y.2.2-deriv (fun u => L ε x (y.1,y.2.1,u)) y.2.2)

def orbit (ε : ℝ) (x : Normal) : ℕ → State
  | 0 => (x,0,0,0)
  | k+1 => step ε (orbit ε x k)

def applySym (m : Sym) (v : Normal) : Normal := (m.1*v.1+m.2.1*v.2,m.2.1*v.1+m.2.2*v.2)
def perpendicular (v : Normal) : Normal := (-v.2,v.1)
def dot (u v : Normal) := u.1*v.1+u.2*v.2
def scaleVec (s : ℝ) (v : Normal) : Normal := (s*v.1,s*v.2)

def DirectionStatement : Prop := ∀ (ε : ℝ) (x : Normal), x ≠ (0,0) →
  let w := perpendicular x
  w ≠ (0,0) ∧ ∀ k : ℕ,
    let p := orbit ε x k
    dot p.1 w = 0 ∧ applySym (psi p.2) w = scaleVec (2*k*ε) w ∧
    applySym (transverseHessian p.2) w = scaleVec (2+2*k*ε+(k*ε)^2) w

def ObstructionStatement : Prop := ∀ (ε : ℝ), 0 < ε → ∀ x : Normal, x ≠ (0,0) →
  (∀ k : ℕ, let y := (orbit ε x k).2
    2*k*ε ≤ |y.1|+|y.2.1|+|y.2.2|) ∧
  ∀ k N : ℕ, 0 < N →
    ((∑ j ∈ Finset.range N, (dot (orbit ε x (k+j)).1 (perpendicular x))^2)/
      ((N:ℝ)*ε*dot (perpendicular x) (perpendicular x))) = 0

def WitnessStatement : Prop := ∀ ε : ℝ, 0 < ε →
  let x : Normal := (Real.sqrt ε,Real.sqrt ε)
  x ≠ (0,0) ∧ transverseHessian (orbit ε x 0).2 = scale 2 identity ∧
    (orbit ε x 0).1.1^2+(orbit ε x 0).1.2^2 = 2*ε

end EoS.R3.DoubleEntry

module

public import EoS.R4ActionLocal
public import EoS.R5ConeActionIteration

/- Goal: stable elimination and a corrected action law in a coupled loss.
   Progress: exact true Euclidean step and prepared-coordinate conjugacy.
   Next: propagate the cubic physical pair defect through a finite horizon. -/
@[expose] public section
noncomputable section
namespace EoS.R5.CoupledPolynomial
open R3.Action R4.Action
open scoped ContDiff

/-- The order of the coordinates is critical normal x, base y, stable normal w. -/
abbrev Point := Phase × ℝ

def potential (φ ψ a D b ε x y w : ℝ) :=
  (2+y)*x^2/2 + φ*x^3 + ψ*x^4 + w^2/2 + a*x^2*w + ε*(-y+D*x^2/2+b*w)

def trueStep (φ ψ a D b ε : ℝ) (p : Point) : Point :=
  let x := p.1.1
  let y := p.1.2
  let w := p.2
  ((x-deriv (fun z => potential φ ψ a D b ε z y w) x,
    y-deriv (fun z => potential φ ψ a D b ε x z w) y),
    w-deriv (fun z => potential φ ψ a D b ε x y z) w)

theorem true_step_eq (φ ψ a D b ε : ℝ) (p : Point) :
    let x := p.1.1
    let y := p.1.2
    let w := p.2
    trueStep φ ψ a D b ε p = ((-x*(1+y+3*φ*x+4*ψ*x^2+2*a*w+ε*D),
      y+ε-x^2/2),-a*x^2-ε*b) := by
  intro x y w
  let X := hasDerivAt_id x
  let Y := hasDerivAt_id y
  let W := hasDerivAt_id w
  have dx₁ := (((((X.pow 2).const_mul (2+y)).div_const 2).add ((X.pow 3).const_mul φ)).add
    ((X.pow 4).const_mul ψ)).add_const (w^2/2)
  have dx := (dx₁.add (((X.pow 2).const_mul a).mul_const w)).add
    ((((((X.pow 2).const_mul D).div_const 2).const_add (-y)).add_const (b*w)).const_mul ε)
  have dy₁ := ((((((Y.const_add 2).mul_const (x^2)).div_const 2).add_const (φ*x^3)).add_const
    (ψ*x^4)).add_const (w^2/2)).add_const (a*x^2*w)
  have dy := dy₁.add (((Y.neg.add_const (D*x^2/2)).add_const (b*w)).const_mul ε)
  have dw₁ := (((W.pow 2).div_const 2).const_add ((2+y)*x^2/2+φ*x^3+ψ*x^4)).add
    (W.const_mul (a*x^2))
  have dw := dw₁.add (((W.const_mul b).const_add (-y+D*x^2/2)).const_mul ε)
  have hx : HasDerivAt (fun z => potential φ ψ a D b ε z y w) _ x := dx
  have hy : HasDerivAt (fun z => potential φ ψ a D b ε x z w) _ y := dy
  have hw : HasDerivAt (fun z => potential φ ψ a D b ε x y z) _ w := dw
  change ((x-deriv _ x,y-deriv _ y),w-deriv _ w) = _
  rw [hx.deriv,hy.deriv,hw.deriv]
  ext <;> dsimp <;> ring

def normalized (a D b t : ℝ) (z : Point) : Point :=
  ((z.1.1/t,z.1.2/t+t*(D-2*a*b)),z.2/t^2+b)

def raw (a C d t : ℝ) (p : Point) : Point :=
  let x := p.1.1
  let u := p.1.2
  ((-x*(1+t*(u+C*x)+t^2*(d*x^2+2*a*p.2)),u+t*(1-x^2/2)),-a*x^2)

theorem normalized_step (φ ψ a D b : ℝ) {t : ℝ} (ht : t ≠ 0) (p : Point) :
    normalized a D b t (trueStep φ ψ a D b (t^2) p) =
      raw a (3*φ) (4*ψ) t (normalized a D b t p) := by
  rw [true_step_eq]
  ext <;> dsimp [normalized,raw] <;> field_simp <;> ring

/-- The prepared variable e resolves the discrepancy from w* at scale t³.
    raw has already translated the stable tilt by εb. -/
def unprepare (a t : ℝ) (p : Point) : Point := (p.1,-a*p.1.1^2+t*p.2)

def prepare (a t : ℝ) (p : Point) : Point := (p.1,(p.2+a*p.1.1^2)/t)

def increment (a C d t : ℝ) (p : Point) :=
  p.1.2+C*p.1.1+t*(d*p.1.1^2+2*a*t*p.2)

/-- A polynomial map, regular even at t=0. Here d=4ψ_eff. -/
def step (a C d t : ℝ) (p : Point) : Point :=
  let x := p.1.1
  let u := p.1.2
  let j := increment a C d t p
  ((-x*(1+t*j),u+t*(1-x^2/2)),a*x^2*(2*j+t*j^2))

theorem unprepare_step (a C d t : ℝ) (p : Point) :
    unprepare a t (step a C (d-2*a^2) t p) = raw a C d t (unprepare a t p) := by
  ext <;> dsimp [unprepare,step,raw,increment] <;> ring

theorem prepare_step (a C d : ℝ) {t : ℝ} (ht : t ≠ 0) (p : Point) :
    prepare a t (raw a C d t p) = step a C (d-2*a^2) t (prepare a t p) := by
  ext <;> dsimp [prepare,step,raw,increment] <;> field_simp <;> ring

/-- At the first step e is bounded on compact initial x,u,W, independently
    of the initially unprepared quantity (W+a x²)/t. -/
def enter (a C d t : ℝ) (p : Point) : Point :=
  let j := p.1.2 + C*p.1.1+t*(d*p.1.1^2+2*a*p.2)
  ((-p.1.1*(1+t*j),p.1.2+t*(1-p.1.1^2/2)),a*p.1.1^2*(2*j+t*j^2))

theorem prepare_first (a C d : ℝ) {t : ℝ} (ht : t ≠ 0) (p : Point) :
    prepare a t (raw a C d t p) = enter a C d t p := by
  ext <;> dsimp [prepare,enter,raw] <;> field_simp <;> ring

/-- The prepared fast step differs from the effective scalar polynomial
    by one explicit term of order t³. -/
theorem view_step (a C d t : ℝ) (p : Point) :
    (step a C d t p).1 = scaled 0 0 C d t p.1 + (t^3*(-2*a*p.1.1*p.2),0) := by
  ext <;> dsimp [step,scaled,increment] <;> ring

#print axioms true_step_eq
#print axioms normalized_step
#print axioms unprepare_step
#print axioms prepare_step
#print axioms prepare_first
#print axioms view_step
end EoS.R5.CoupledPolynomial

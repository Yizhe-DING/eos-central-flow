module

public import EoS.R5FlatStatement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Rotating normal eigenframe over an affine two-dimensional Morse–Bott valley.
The goal is the genuine Euclidean GD tangent remainder at the balanced entrances.
The identities below are verified individually before the module goes into EoS. -/

@[expose] public section
noncomputable section

open scoped ContDiff
namespace EoS.R5.FermiGauge

def sharp (u : ℝ) : ℝ := 2+u+u^2

/-- The two columns of the rotation are the critical and stable normal axes. -/
def toX (y x w : ℝ) : ℝ := Real.cos y*x - Real.sin y*w
def toW (y x w : ℝ) : ℝ := Real.sin y*x + Real.cos y*w
def normalX (y X W : ℝ) : ℝ := Real.cos y*X + Real.sin y*W
def normalW (y X W : ℝ) : ℝ := -Real.sin y*X + Real.cos y*W

def ambient (ε u y X W : ℝ) : ℝ :=
  sharp u*(normalX y X W)^2/2 + (normalW y X W)^2/2 + ε*(-u/2-y)
def pull (ε u y x w : ℝ) : ℝ :=
  sharp u*x^2/2 + w^2/2 + ε*(-u/2-y)

theorem frame_orthonormal (y : ℝ) :
    (Real.cos y)^2+(Real.sin y)^2=1 ∧
    (-Real.sin y)^2+(Real.cos y)^2=1 ∧
    Real.cos y*(-Real.sin y)+Real.sin y*Real.cos y=0 := by
  have h := Real.sin_sq_add_cos_sq y
  exact ⟨by linarith, by nlinarith, by ring⟩

theorem chart_inverse (y x w : ℝ) :
    normalX y (toX y x w) (toW y x w)=x ∧ normalW y (toX y x w) (toW y x w)=w := by
  have h := Real.sin_sq_add_cos_sq y
  unfold normalX normalW toX toW
  constructor
  · linear_combination x*h
  · linear_combination w*h

theorem inverse_chart (y X W : ℝ) :
    toX y (normalX y X W) (normalW y X W)=X ∧ toW y (normalX y X W) (normalW y X W)=W := by
  have h := Real.sin_sq_add_cos_sq y
  unfold normalX normalW toX toW
  constructor
  · linear_combination X*h
  · linear_combination W*h

theorem pullback_identity (ε u y x w : ℝ) :
    ambient ε u y (toX y x w) (toW y x w) = pull ε u y x w := by
  simp [ambient, pull, (chart_inverse y x w).1, (chart_inverse y x w).2]

theorem ambient_smooth (ε : ℝ) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ambient ε p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold ambient normalX normalW sharp
  fun_prop

theorem sharp_gap (u : ℝ) : 1 < sharp u := by
  unfold sharp
  nlinarith [sq_nonneg (u+1/2)]

theorem valley_zero_set (u y X W : ℝ) :
    0 ≤ ambient 0 u y X W ∧ (ambient 0 u y X W=0 ↔ X=0 ∧ W=0) := by
  have hp := sharp_gap u
  have hn : 0 ≤ sharp u * (normalX y X W)^2 := by positivity
  simp only [ambient, zero_mul, add_zero]
  refine ⟨by positivity, ⟨fun h => ?_, ?_⟩⟩
  · have hw : normalW y X W = 0 := by nlinarith [sq_nonneg (normalW y X W)]
    have hx : normalX y X W = 0 := by
      by_contra hne
      have hh := mul_pos (show 0<sharp u by linarith) (sq_pos_of_ne_zero hne)
      nlinarith
    have hi := inverse_chart y X W
    simpa [hx, hw, toX, toW, eq_comm] using hi
  · rintro ⟨rfl,rfl⟩
    simp [normalX, normalW]

/-- At fixed base the Hessian bilinear form evaluated on the rotated normal directions. -/
theorem normal_hessian (u y a b c d : ℝ) :
    deriv (fun l : ℝ => deriv (fun k : ℝ =>
      ambient 0 u y (toX y (l*a+k*c) (l*b+k*d)) (toW y (l*a+k*c) (l*b+k*d))) 0) 0
      = sharp u*a*c + b*d := by
  simp_rw [pullback_identity]
  unfold pull
  simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul]
  ring

/-- F1 for the full fiber, including every stable direction of this example. -/
theorem normal_line_exact (y x w a b : ℝ) :
    normalX y (toX y x w + toX y a b) (toW y x w + toW y a b) = x+a ∧
    normalW y (toX y x w + toX y a b) (toW y x w + toW y a b) = w+b := by
  have hx : toX y x w + toX y a b = toX y (x+a) (w+b) := by unfold toX; ring
  have hw : toW y x w + toW y a b = toW y (x+a) (w+b) := by unfold toW; ring
  rw [hx, hw]
  exact chart_inverse y _ _

/-- F2 computes both projections of the actual Cartesian gradient at every point. -/
theorem normal_gradient_exact (ε u y x w : ℝ) :
    let X := toX y x w
    let W := toW y x w
    let gx := deriv (fun z => ambient ε u y z W) X
    let gw := deriv (fun z => ambient ε u y X z) W
    normalX y gx gw = deriv (fun a => pull ε u y a w) x ∧
      normalW y gx gw = deriv (fun b => pull ε u y x b) w := by
  dsimp only
  have dx (X W : ℝ) : deriv (fun z => ambient ε u y z W) X =
      sharp u * normalX y X W * Real.cos y - normalW y X W * Real.sin y := by
    unfold ambient normalX normalW
    simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul]
    ring
  have dw (X W : ℝ) : deriv (fun z => ambient ε u y X z) W =
      sharp u * normalX y X W * Real.sin y + normalW y X W * Real.cos y := by
    unfold ambient normalX normalW
    simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul]
    ring
  rw [dx, dw, (chart_inverse y x w).1, (chart_inverse y x w).2]
  unfold normalX normalW pull
  simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul]
  have h := Real.sin_sq_add_cos_sq y
  constructor
  · linear_combination sharp u*x*h
  · linear_combination w*h

def actualY (ε u y X W : ℝ) : ℝ := y - deriv (fun v => ambient ε u v X W) y
def chartY (ε u y x w : ℝ) : ℝ := y - deriv (fun v => pull ε u v x w) y

/-- In Cartesian coordinates Euclidean GD is the subtraction of each ordinary partial. -/
def gd (ε u y X W : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((u-deriv (fun z => ambient ε z y X W) u, actualY ε u y X W),
    (X-deriv (fun z => ambient ε u y z W) X, W-deriv (fun z => ambient ε u y X z) W))

/-- F5 on the whole chart. The connection acts by (−w,x) on the normal
coordinates; the pullback eigenvalues are sharp(u) and 1. -/
theorem connection_remainder (ε u y x w : ℝ) :
    actualY ε u y (toX y x w) (toW y x w) - chartY ε u y x w =
      (1-sharp u)*x*w := by
  have dx (X W : ℝ) : HasDerivAt (fun v => normalX v X W) (normalW y X W) y := by
    unfold normalX normalW
    convert ((Real.hasDerivAt_cos y).mul_const X).add ((Real.hasDerivAt_sin y).mul_const W) using 1
  have dw (X W : ℝ) : HasDerivAt (fun v => normalW v X W) (-normalX y X W) y := by
    unfold normalX normalW
    convert (((Real.hasDerivAt_sin y).neg).mul_const X).add ((Real.hasDerivAt_cos y).mul_const W) using 1
    ring
  have da (X W : ℝ) := (((((dx X W).pow 2).const_mul (sharp u)).div_const 2).add
      (((dw X W).pow 2).div_const 2)).add
        (((hasDerivAt_id y).const_sub (-u/2)).const_mul ε)
  unfold actualY chartY pull
  rw [(show deriv (fun v => ambient ε u v (toX y x w) (toW y x w)) y = _ from (da (toX y x w) (toW y x w)).deriv)]
  simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul,
    (chart_inverse y x w).1, (chart_inverse y x w).2]
  ring

theorem actual_y_zero (ε x w : ℝ) : actualY ε 0 0 x w = ε - x*w := by
  unfold actualY ambient normalX normalW sharp
  simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul]
  ring

theorem chart_y_zero (ε x w : ℝ) : chartY ε 0 0 x w = ε := by
  unfold chartY pull
  simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul]

theorem gd_entry (t w : ℝ) :
    gd (t^2) 0 0 t w = ((0,t^2-t*w),(-t,0)) := by
  unfold gd
  rw [actual_y_zero]
  unfold ambient normalX normalW sharp
  simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul]
  refine ⟨by ring, by ring, by ring⟩

/-- The Fermi chart and its inverse leave y unchanged, so this is also the
y component of the transformed Euclidean step at (0,0,t,w). -/
theorem tangent_remainder (t w : ℝ) :
    actualY (t^2) 0 0 (toX 0 t w) (toW 0 t w) - chartY (t^2) 0 0 t w = -t*w := by
  simp [actual_y_zero, chart_y_zero, toX, toW]

/-- Compute the projected central flow from the two valley gradients in the
induced identity metric. The line u=0 stays on the critical level. -/
theorem center_geometry (y : ℝ) :
    sharp 0=2 ∧ deriv sharp 0=1 ∧
    deriv (fun u => pull 1 u y 0 0) 0 = -1/2 ∧
    deriv (fun v => pull 1 0 v 0 0) y = -1 ∧
    -2 * deriv sharp 0 * deriv (fun u => pull 1 u y 0 0) 0 / (deriv sharp 0)^2=1 ∧
    HasDerivAt (fun t : ℝ => ((0:ℝ), t)) (0,1) y := by
  have hs : deriv sharp 0=1 := by
    unfold sharp
    simp (disch := fun_prop) [deriv_fun_add]
  have hu : deriv (fun u => pull 1 u y 0 0) 0 = -1/2 := by
    simp [pull]
  have hy : deriv (fun v => pull 1 0 v 0 0) y = -1 := by simp [pull]
  exact ⟨by norm_num [sharp], hs, hu, hy, by rw [hs, hu]; norm_num,
    (hasDerivAt_const y 0).prodMk (hasDerivAt_id y)⟩

theorem balanced_entries {t : ℝ} (ht : 0<t) :
    |t| = Real.sqrt (t^2)*Real.exp (-(0:ℝ)) ∧
    |t^2| ≤ t^2 ∧ |-(t^2)| ≤ t^2 ∧ deriv (fun x => pull 1 0 0 x 0 - pull 0 0 0 x 0) 0=0 := by
  have heq : (fun x => pull 1 0 0 x 0 - pull 0 0 0 x 0) = fun _ => (0:ℝ) := by
    funext x; simp [pull]
  simp [heq, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.le, abs_of_pos ht]

end EoS.R5.FermiGauge

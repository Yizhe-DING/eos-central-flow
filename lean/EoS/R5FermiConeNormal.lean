module
public import EoS.R5FermiGaugeMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! R5-04. Evaluate the complete normal remainder in the rotating eigenframe.
Its stable component sees a first-order sine and its critical component a
second-order cosine. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiGauge.Model
open Flat (Vec Pt)
open Flat.Witness (vec2)

private theorem flat_normal (p : Pt 2 1) (ε : ℝ) :
    (Flat.gd data ε p).2 = vec2 ((1-sharp p.1)*p.2 0) 0 := by
  ext i
  have hd : fderiv ℝ (fun x => Flat.loss data ε (p.1,x)) p.2 =
      fderiv ℝ (fun x => g (p.1,x)) p.2 := by
    change fderiv ℝ (fun x => g (p.1,x) + ε*(-p.1 0/2-p.1 1)) p.2 = _
    rw [fderiv_add_const]
  change p.2 i - fderiv ℝ (fun x => Flat.loss data ε (p.1,x)) p.2 (EuclideanSpace.single i 1) = _
  rw [hd,normal_dir]
  fin_cases i <;> simp [vec2,EuclideanSpace.single]
  ring

/-- After the normal Euler update the old-frame stable component vanishes
identically. The new frame is then evaluated at the true next footpoint. -/
theorem normal_remainder_formula (p : Pt 2 1) (ε : ℝ) :
    let a := (1-sharp p.1)*p.2 0
    let d := ε+a*p.2 1
    (remainder ε p).2 = vec2 (a*(Real.cos d-1)) (-a*Real.sin d) := by
  let u := p.1 0
  let y := p.1 1
  let x := p.2 0
  let w := p.2 1
  let X := toX y x w
  let W := toW y x w
  let gx := deriv (fun z => ambient ε u y z W) X
  let gw := deriv (fun z => ambient ε u y X z) W
  let a := (1-FermiGauge.sharp u)*x
  let d := ε+a*w
  have cy : chartY ε u y x w = y+ε := by
    unfold chartY pull
    simp (disch := fun_prop) [deriv_fun_add,deriv_fun_mul]
  have cy' : actualY ε u y X W = y + d := by
    have := connection_remainder ε u y x w
    rw [cy] at this
    dsimp [X,W,d,a]
    linarith
  obtain ⟨px,pw⟩ := normal_gradient_exact ε u y x w
  change normalX y gx gw = _ at px
  change normalW y gx gw = _ at pw
  have hx : normalX y (X-gx) (W-gw) = a := by
    have hi := (chart_inverse y x w).1
    change normalX y X W = x at hi
    simp (disch := fun_prop) [pull,deriv_fun_add,deriv_fun_mul] at px
    unfold normalX at *
    dsimp [a]
    linarith
  have hw : normalW y (X-gx) (W-gw) = 0 := by
    have hi := (chart_inverse y x w).2
    change normalW y X W = w at hi
    simp (disch := fun_prop) [pull,deriv_fun_add,deriv_fun_mul] at pw
    unfold normalW at *
    linarith
  have rotX (b c : ℝ) : normalX (y+d) b c =
      Real.cos d*normalX y b c + Real.sin d*normalW y b c := by
    simp only [normalX,normalW,Real.cos_add,Real.sin_add]
    ring
  have rotW (b c : ℝ) : normalW (y+d) b c =
      -Real.sin d*normalX y b c + Real.cos d*normalW y b c := by
    simp only [normalX,normalW,Real.cos_add,Real.sin_add]
    ring
  change (step ε p).2 - (Flat.gd data ε p).2 = _
  rw [flat_normal]
  change vec2 (normalX (actualY ε u y X W) (X-gx) (W-gw))
      (normalW (actualY ε u y X W) (X-gx) (W-gw)) - vec2 a 0 =
      vec2 (a*(Real.cos d-1)) (-a*Real.sin d)
  rw [cy',rotX,rotW,hx,hw]
  ext i
  fin_cases i <;> simp [vec2] <;> ring

private theorem abs_cos_sub_one (d : ℝ) : |Real.cos d-1| ≤ d^2/2 := by
  have eq : Real.cos d-1 = -2*(Real.sin (d/2))^2 := by
    have := Real.cos_two_mul (d/2)
    rw [show 2*(d/2)=d by ring] at this
    linarith [Real.sin_sq_add_cos_sq (d/2)]
  have hs : (Real.sin (d/2))^2 ≤ (d/2)^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x:=d/2)) 2
  rw [eq,abs_of_nonpos (by nlinarith [sq_nonneg (Real.sin (d/2))])]
  nlinarith

/-- No small stable-axis regularity is needed. The critical estimate in fact
gains one additional factor of √λ on this rotation-only example. -/
theorem normal_cone_bounds {p : Pt 2 1} {ε K S : ℝ} (hε : 0 ≤ ε)
    (hS : 0 ≤ S) (hx : |1-sharp p.1| ≤ S)
    (hw : |p.2 1| ≤ K*(ε+(p.2 0)^2)) (hsmall : ε+(p.2 0)^2 ≤ 1) :
    let weight := ε+(p.2 0)^2
    |(remainder ε p).2 0| ≤ S*(1+S*K)^2*weight^2 ∧
    |(remainder ε p).2 1| ≤ S*(1+S*K)*weight*Real.sqrt weight := by
  let weight := ε+(p.2 0)^2
  let δ := Real.sqrt weight
  let a := (1-sharp p.1)*p.2 0
  let d := ε+a*p.2 1
  have hl : 0≤weight := by dsimp [weight]; positivity
  have hδ : 0≤δ := Real.sqrt_nonneg _
  have hx' : |p.2 0| ≤ δ := by
    have := Real.sq_sqrt hl
    dsimp [δ,weight] at *
    nlinarith [sq_abs (p.2 0),abs_nonneg (p.2 0)]
  have h1 : δ ≤ 1 := by
    have := Real.sq_sqrt hl
    change weight ≤ 1 at hsmall
    nlinarith
  have ha : |a| ≤ S*δ := by
    rw [abs_mul]
    exact mul_le_mul hx hx' (abs_nonneg _) hS
  have ha' : |a| ≤ S := ha.trans (by nlinarith [mul_nonneg hS (sub_nonneg.mpr h1)])
  have he : ε ≤ weight := by dsimp [weight]; nlinarith [sq_nonneg (p.2 0)]
  have hd : |d| ≤ (1+S*K)*weight := by
    calc |d| ≤ |ε| + |a*p.2 1| := abs_add_le ..
         _ ≤ ε + S*(K*weight) := by
           rw [abs_of_nonneg hε,abs_mul]
           exact add_le_add le_rfl (mul_le_mul ha' hw (abs_nonneg _) hS)
         _ ≤ _ := by linarith
  have h2 : d^2 ≤ ((1+S*K)*weight)^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg d) hd 2
  rw [normal_remainder_formula]
  change |a*(Real.cos d-1)| ≤ _ ∧ |-a*Real.sin d| ≤ _
  constructor
  · rw [abs_mul]
    have hcos := (abs_cos_sub_one d).trans (show d^2/2 ≤ ((1+S*K)*weight)^2 by
      nlinarith [sq_nonneg d])
    exact (mul_le_mul ha' hcos (abs_nonneg _) hS).trans_eq (by ring)
  · rw [abs_mul,abs_neg]
    exact (mul_le_mul ha (Real.abs_sin_le_abs.trans hd) (abs_nonneg _) (mul_nonneg hS hδ)).trans_eq (by dsimp [δ,weight]; ring)

#print axioms normal_remainder_formula
#print axioms normal_cone_bounds
end EoS.R5.FermiGauge.Model

module

public import EoS.R4Extra
public import EoS.R4CycleGlobal
public import EoS.R4Geometry

@[expose] public section
noncomputable section
namespace EoS.R4
open Set MeasureTheory EoS.R3.Action
open scoped ContDiff

/-- Two distinct turning points enclosing strictly positive area. -/
theorem disk_witness : ∃ b d H lo hi : ℝ, 0<b ∧ 0<d ∧ lo<hi ∧
    V b d lo=H ∧ V b d hi=H ∧ 0 < ∫ l in lo..hi, width b d H l := by
  let L := Real.log 2
  have hp : 0<L := Real.log_pos (by norm_num)
  let b := 3/(4*L)
  have he : Real.exp L=2 := Real.exp_log (by norm_num)
  have e2 : Real.exp (2*L)=4 := by rw [two_mul,Real.exp_add,he]; norm_num
  have mid : V b 1 (L/2)=1/8 := by
    unfold V
    rw [show 2*(L/2)=L by ring,he]
    dsimp [b]; field_simp; ring
  refine ⟨b,1,1/4,0,L,by dsimp [b]; positivity,zero_lt_one,hp,by norm_num [V],?_,?_⟩
  · rw [V,e2]; dsimp [b]; field_simp; ring
  let W := width b 1 (1/4)
  have c : Continuous W := by unfold W width V; fun_prop
  apply intervalIntegral.integral_pos hp c.continuousOn (fun l _ => mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  refine ⟨L/2,⟨by linarith,by linarith⟩,?_⟩
  unfold W width; rw [mid]; norm_num

/-- The adapted-frame assumption holds with both a nonzero normal gradient and
a multiplier with nonzero tangential derivative. -/
theorem frame_witness :
    ∃ s h w : Frame 1 → ℝ, ContDiff ℝ ∞ s ∧ ContDiff ℝ ∞ h ∧ DifferentiableAt ℝ w 0 ∧
    (∀ i : Fin 1, partialD s (some i) 0=0) ∧ partialD s none 0=1 ∧
    partialD w (some 0) 0=1 := by
  let s (p : Frame 1) := p none
  let w (p : Frame 1) := 1+p (some 0)
  let h (p : Frame 1) := p (some 0)^2-p none
  have d (i : Option (Fin 1)) := ((ContinuousLinearMap.proj i : Frame 1 →L[ℝ] ℝ)).hasFDerivAt (x:=(0 : Frame 1))
  have df (i : Option (Fin 1)) : HasFDerivAt (fun p : Frame 1 => p i)
      (ContinuousLinearMap.proj i : Frame 1 →L[ℝ] ℝ) 0 := d i
  refine ⟨s,h,w,by unfold s; fun_prop,by unfold h; fun_prop,by unfold w; fun_prop,?_,?_,?_⟩
  · intro i
    unfold partialD s
    rw [(df none).fderiv]; simp
  · unfold partialD s; rw [(df none).fderiv]; simp
  · unfold partialD w
    have H := (d (some 0)).const_add 1
    change HasFDerivAt (fun p : Frame 1 => 1+p (some 0)) _ 0 at H
    rw [H.fderiv]; simp

/-- Even the leading centre of a cubic well need not be a periodic point
at a positive step size. The exact two-step displacement is negative. -/
theorem centre_counterexample (x : ℝ) (hx : 0<x) :
    let ε := x^2/2
    let T := Action.gd 0 0 (1/3) 0 ε
    0<ε ∧ x^2=2*ε ∧ (T (T (x,0))).2 < 0 := by
  let ε := x^2/2
  let T := Action.gd 0 0 (1/3) 0 ε
  have raw (w r : ℝ) : T (w,r)=(-(1+r)*w-w^2,r+ε-w^2/2) := by
    let dx := hasDerivAt_id w
    let dr := hasDerivAt_id r
    have fx : HasDerivAt (fun X => (2+r)*X^2/2+1/3*X^3+ε*(-r)) _ w :=
      ((((dx.pow 2).const_mul (2+r)).div_const 2).add ((dx.pow 3).const_mul (1/3))).add_const _
    have fy : HasDerivAt (fun R => (2+R)*w^2/2+1/3*w^3+ε*(-R)) _ r :=
      ((((dr.const_add 2).mul_const (w^2)).div_const 2).add_const _).add (dr.neg.const_mul ε)
    dsimp only [T,Action.gd,Action.loss]
    simp only [zero_mul,zero_div,add_zero]
    rw [fx.deriv,fy.deriv]
    ext <;> dsimp <;> ring
  refine ⟨by positivity,by ring,?_⟩
  change (T (T (x,0))).2 < 0
  rw [raw x 0,raw]
  dsimp only [Prod.snd,ε]
  nlinarith only [sq_pos_of_pos hx,pow_pos hx 3,pow_pos hx 4]

end EoS.R4

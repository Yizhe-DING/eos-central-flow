module

public import EoS.R5FlatWitnessGeometry
public import Mathlib.Analysis.InnerProductSpace.Calculus

public section
noncomputable section
namespace EoS.R5.Flat.Witness

private theorem lin_inner {d : ℕ} (a z : Vec d) :
    fderiv ℝ (fun v => inner ℝ a v) z = innerSL ℝ a := (innerSL ℝ a).hasFDerivAt.fderiv

@[local fun_prop] private theorem inner_diff {d : ℕ} (a z : Vec d) : DifferentiableAt ℝ (fun x => inner ℝ a x) z :=
  (innerSL ℝ a).differentiableAt

/-- The three components of the derivative in an arbitrary Cartesian direction. -/
theorem normal_derivative (p : ℝ) (y : Vec 2) (z η : Vec 3) :
    let x := inner ℝ (axis y) z
    let w := inner ℝ (stableOne y) z
    let u := inner ℝ stableTwo z
    fderiv ℝ (fun v => potential p (y,v)) z η =
      (sharp y*x+3*x^2/10+4*p*x^3+x*(w+u)/4+6*x^5)*inner ℝ (axis y) η +
      (w/2+x^2/8)*inner ℝ (stableOne y) η + (3*u/2+x^2/8)*inner ℝ stableTwo η := by
  dsimp only [potential,Prod.fst,Prod.snd]
  simp (disch := fun_prop) only [div_eq_mul_inv,fderiv_fun_add,fderiv_fun_mul,fderiv_fun_pow,
    lin_inner,innerSL_apply_apply,add_apply,
    smul_apply,smul_eq_mul,nsmul_eq_mul]
  norm_num
  ring

/-- The full Cartesian Hessian at arbitrary normal offset. -/
theorem normal_hessian (p : ℝ) (y : Vec 2) (z η ζ : Vec 3) :
    let A := fun v => inner ℝ (axis y) v
    let W := fun v => inner ℝ (stableOne y) v
    let U := fun v => inner ℝ stableTwo v
    hess (fun v => potential p (y,v)) z η ζ =
      (sharp y+3*A z/5+12*p*(A z)^2+(W z+U z)/4+30*(A z)^4)*A η*A ζ +
      A z/4*((W ζ+U ζ)*A η+(W η+U η)*A ζ) + W η*W ζ/2+3*U η*U ζ/2 := by
  simp only [hess,normal_derivative]
  simp (disch := fun_prop) only [div_eq_mul_inv,fderiv_fun_add,fderiv_fun_mul,fderiv_fun_pow,
    lin_inner,innerSL_apply_apply,add_apply,smul_apply,smul_eq_mul,nsmul_eq_mul]
  norm_num
  ring

theorem actual_block (p : ℝ) (y : Vec 2) (η : Vec 3) :
    normalBlock (potential p) y η = (sharp y * inner ℝ (axis y) η) • axis y +
      (inner ℝ (stableOne y) η/2) • stableOne y + (3*inner ℝ stableTwo η/2) • stableTwo := by
  ext i
  change hess (fun z => potential p (y,z)) 0 η (EuclideanSpace.single i 1) = _
  rw [normal_hessian]
  simp [EuclideanSpace.inner_single_right]
  ring

theorem actual_cubic (p : ℝ) (D : Data 2 2) (hg : D.g = potential p) (hv : D.v = axis) (y : Vec 2) :
    cubicVector D y = (3/5:ℝ) • axis y + (1/4:ℝ) • stableOne y + (1/4:ℝ) • stableTwo := by
  ext i
  change fderiv ℝ (fun z => hess (fun x => D.g (y,x)) z (D.v y) (D.v y)) 0
    (EuclideanSpace.single i 1) = _
  rw [hg,hv]
  simp only [normal_hessian,frame_aa,frame_wa,frame_ua,mul_one,mul_zero,add_zero]
  simp (disch := fun_prop) only [div_eq_mul_inv,fderiv_fun_add,fderiv_fun_mul,fderiv_fun_pow,
    lin_inner,innerSL_apply_apply,add_apply,smul_apply,smul_eq_mul,nsmul_eq_mul]
  simp [EuclideanSpace.inner_single_right]
  ring

@[simp] theorem axis_unit (y : Vec 2) : ‖axis y‖ = 1 := by
  have H := frame_aa y
  rw [real_inner_self_eq_norm_sq] at H
  nlinarith only [H,norm_nonneg (axis y)]

theorem actual_fourth (p : ℝ) (y : Vec 2) :
    (deriv^[4] (fun t : ℝ => potential p (y,t • axis y))) 0 = 24*p := by
  have line : (fun t : ℝ => potential p (y,t • axis y)) =
      fun t => (sharp y/2)*t^2 + (1/10:ℝ)*t^3 + p*t^4 + t^6 := by
    funext t
    simp [potential,real_inner_smul_right]
    ring
  rw [line,← iteratedDeriv_eq_iterate]
  simp (disch := fun_prop) only [iteratedDeriv_fun_add,iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_pow_zero]
  norm_num
  ring

theorem actual_drive (p : Vec 2) :
    grad (fun x => tilt (p,x)) 0 = axis p + stableOne p + (2:ℝ) • stableTwo := by
  ext i
  change fderiv ℝ (fun x => tilt (p,x)) 0 (EuclideanSpace.single i 1) = _
  unfold tilt
  simp (disch := fun_prop) only [fderiv_fun_add,fderiv_fun_mul,lin_inner,innerSL_apply_apply,
    add_apply,smul_apply,smul_eq_mul]
  simp [EuclideanSpace.inner_single_right]

#print axioms normal_derivative
#print axioms normal_hessian
#print axioms actual_block
#print axioms actual_cubic
#print axioms actual_fourth
#print axioms actual_drive

end EoS.R5.Flat.Witness

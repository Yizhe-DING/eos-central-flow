module

public import EoS.R5FlatWitnessGeometry
public import Mathlib.Analysis.Calculus.FDeriv.WithLp

public section
noncomputable section
namespace EoS.R5.Flat.Witness

private abbrev atCoord {d : ℕ} (i : Fin d) : Vec d →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
private theorem dcoord {d : ℕ} (i : Fin d) (y : Vec d) :
    fderiv ℝ (fun z : Vec d => z i) y = atCoord i := (atCoord i).hasFDerivAt.fderiv
@[local simp] private theorem coord_value {d : ℕ} (i : Fin d) (y : Vec d) : atCoord i y = y i := rfl

private def sx (y : Vec 2) := 1+2*y 0+y 1
private def st (y : Vec 2) := y 0+2*y 1
private def hbar (y : Vec 2) := -y 0-y 1+(y 0)^2/2

private theorem sharp_dir (y v : Vec 2) : fderiv ℝ sharp y v = sx y*v 0 + st y*v 1 := by
  unfold sharp sx st
  simp (disch := fun_prop) only [fderiv_fun_add,fderiv_fun_pow,fderiv_fun_mul,dcoord,
    add_apply,smul_apply,smul_eq_mul,nsmul_eq_mul,coord_value]
  norm_num
  ring

private theorem hbar_dir (y v : Vec 2) : fderiv ℝ hbar y v = (-1+y 0)*v 0-v 1 := by
  unfold hbar
  simp (disch := fun_prop) only [div_eq_mul_inv,fderiv_fun_add,fderiv_fun_sub,fderiv_fun_neg,
    fderiv_fun_mul,fderiv_fun_pow,dcoord,add_apply,smul_apply,smul_eq_mul,nsmul_eq_mul,coord_value]
  norm_num
  ring

private theorem chart_grad_sharp (y : Vec 2) : grad sharp y = vec2 (sx y) (st y) := by
  ext i
  change fderiv ℝ sharp y (EuclideanSpace.single i 1) = _
  rw [sharp_dir]
  fin_cases i <;> norm_num [vec2,EuclideanSpace.single,PiLp.single_apply]

private theorem chart_grad_h (y : Vec 2) : grad hbar y = vec2 (-1+y 0) (-1) := by
  ext i
  change fderiv ℝ hbar y (EuclideanSpace.single i 1) = _
  rw [hbar_dir]
  fin_cases i <;> norm_num [vec2,EuclideanSpace.single,PiLp.single_apply]

private theorem hV_eq (D : Data 2 2) (hh : D.h = tilt) : hV D = hbar := by
  funext y; simp [hV,hh,tilt,hbar]

theorem chart_hessian_sharp (y a b : Vec 2) : hess sharp y a b =
    (2*b 0+b 1)*a 0+(b 0+2*b 1)*a 1 := by
  simp only [hess,sharp_dir,sx,st]
  simp (disch := fun_prop) only [fderiv_fun_add,fderiv_fun_mul,dcoord,add_apply,smul_apply,smul_eq_mul,coord_value]
  simp
  ring

theorem chart_hessian_tilt (D : Data 2 2) (hh : D.h=tilt) (y a b : Vec 2) :
    hess (hV D) y a b = b 0*a 0 := by
  rw [hV_eq D hh]
  simp only [hess,hbar_dir]
  simp (disch := fun_prop) only [fderiv_fun_add,fderiv_fun_sub,fderiv_fun_mul,dcoord]
  simp
  ring

theorem chart_origin (D : Data 2 2) (hs : D.s=sharp) (hh : D.h=tilt) :
    grad D.s 0 = vec2 1 0 ∧ slope D 0 = 1 ∧ sigma2 D 0 = 2 ∧ flowField D 0 = vec2 0 1 := by
  have gs : grad D.s 0 = vec2 1 0 := by rw [hs,chart_grad_sharp]; norm_num [sx,st]
  have gh : grad (hV D) 0 = vec2 (-1) (-1) := by rw [hV_eq D hh,chart_grad_h]; norm_num
  have nr : ‖vec2 1 0‖^2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; norm_num [vec2,Fin.sum_univ_succ]
  have sl : slope D 0 = 1 := by unfold slope; rw [gs]; nlinarith only [nr,norm_nonneg (vec2 1 0)]
  have sg : sigma2 D 0 = 2 := by
    rw [sigma2,sl,b,gs,gh,EuclideanSpace.inner_eq_star_dotProduct]
    norm_num [vec2,dotProduct,Fin.sum_univ_succ]
  refine ⟨gs,sl,sg,?_⟩
  rw [flowField,gh,sg,gs]
  ext i; fin_cases i <;> norm_num [vec2]

theorem frame_derivative_origin : fderiv ℝ axis 0 (vec2 0 1) = stableOne 0 := by
  have da : DifferentiableAt ℝ axis 0 := by
    rw [differentiableAt_piLp]
    intro i
    fin_cases i <;> dsimp [axis,vec3] <;> fun_prop
  have per (i : Fin 3) : fderiv ℝ (fun y => (axis y) i) 0 = (atCoord i).comp (fderiv ℝ axis 0) :=
    ((atCoord i).hasFDerivAt.comp 0 da.hasFDerivAt).fderiv
  have dy : HasFDerivAt (fun y : Vec 2 => y 1) (atCoord 1) 0 := (atCoord 1).hasFDerivAt
  ext i
  change (atCoord i).comp (fderiv ℝ axis 0) (vec2 0 1) = _
  rw [← per]
  fin_cases i
  · change fderiv ℝ (fun y : Vec 2 => Real.cos (y 1)) 0 (vec2 0 1) = _
    rw [dy.cos.fderiv]; norm_num [stableOne,vec3,vec2]
  · change fderiv ℝ (fun y : Vec 2 => Real.sin (y 1)) 0 (vec2 0 1) = _
    rw [dy.sin.fderiv]; norm_num [stableOne,vec3,vec2]
  · change fderiv ℝ (fun _ : Vec 2 => (0:ℝ)) 0 (vec2 0 1) = _
    simp [stableOne,vec3]

private def sqSlope (y : Vec 2) := (sx y)^2+(st y)^2

theorem chart_transport (D : Data 2 2) (hs : D.s=sharp) (hh : D.h=tilt) :
    fderiv ℝ (fun y => Real.log (slope D y)) 0 (flowField D 0) = 1 := by
  have eqn : (fun y => Real.log (slope D y)) = fun y => (1/2:ℝ) * Real.log (sqSlope y) := by
    funext y
    have H : (slope D y)^2 = sqSlope y := by
      rw [slope,hs,chart_grad_sharp,EuclideanSpace.real_norm_sq_eq]
      simp [vec2,Fin.sum_univ_succ,sqSlope]
    rw [← H,Real.log_pow]; norm_num; ring
  have dif : DifferentiableAt ℝ sqSlope 0 := by unfold sqSlope sx st; fun_prop
  have nz : sqSlope 0 ≠ 0 := by norm_num [sqSlope,sx,st]
  rw [eqn,(chart_origin D hs hh).2.2.2,(dif.hasFDerivAt.log nz |>.const_mul (1/2:ℝ)).fderiv]
  unfold sqSlope sx st
  simp (disch := fun_prop) only [fderiv_fun_add,fderiv_fun_mul,fderiv_fun_pow,dcoord,
    add_apply,smul_apply,smul_eq_mul,nsmul_eq_mul,coord_value]
  norm_num [vec2]

#print axioms chart_origin
#print axioms chart_hessian_sharp
#print axioms chart_hessian_tilt
#print axioms frame_derivative_origin
#print axioms chart_transport

end EoS.R5.Flat.Witness

module
public import EoS.R5ParabolicTilt
public import EoS.R5FlatFlow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Target: compute the positive-time flow and drift at the parabolic origin
after arclength reparametrization. The calculations use only the inverse
arclength's smoothness, value and first derivative at zero. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ParabolicTilt
open Flat Flat.Witness
open scoped ContDiff

def paraSharp (u : ℝ → ℝ) (y : Vec 2) := factor (y 1) * (1 + (u (y 0))^2)
def paraHeight (u : ℝ → ℝ) (y : Vec 2) := -u (y 0) - y 1 + (paraSharp u y - 2)^2 / 2

private abbrev cp (i : Fin 2) : Vec 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
private theorem dcoord (i : Fin 2) (z : Vec 2) : fderiv ℝ (fun v : Vec 2 => v i) z = cp i :=
  (cp i).hasFDerivAt.fderiv
@[local simp] private theorem cval (i : Fin 2) (v : Vec 2) : cp i v = v i := rfl

private theorem db (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (y : Vec 2) :
    fderiv ℝ (fun z : Vec 2 => u (z 0)) y = deriv u (y 0) • cp 0 :=
  (((hu.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt y (cp 0).hasFDerivAt).fderiv

private def sx (u : ℝ → ℝ) (y : Vec 2) := factor (y 1) * 2 * u (y 0) * deriv u (y 0)
private def sv (u : ℝ → ℝ) (y : Vec 2) := (1+2*y 1) * (1+(u (y 0))^2)

private theorem sharp_dir (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (y w : Vec 2) :
    fderiv ℝ (paraSharp u) y w = sx u y * w 0 + sv u y * w 1 := by
  have du := hu.differentiable (by simp)
  unfold paraSharp sx sv factor
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_mul, fderiv_fun_pow, db u hu,
    dcoord, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, cval]
  norm_num
  ring

private theorem height_dir (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (y w : Vec 2) :
    fderiv ℝ (paraHeight u) y w =
    -(deriv u (y 0) * w 0) - w 1 + (paraSharp u y - 2) * (sx u y * w 0 + sv u y * w 1) := by
  have du := hu.differentiable (by simp)
  have ds : Differentiable ℝ (paraSharp u) := by unfold paraSharp factor; fun_prop
  unfold paraHeight
  simp (disch := fun_prop) only [div_eq_mul_inv, fderiv_fun_add, fderiv_fun_sub, fderiv_fun_neg,
    fderiv_fun_mul, fderiv_fun_pow, db u hu, dcoord, add_apply, smul_apply, smul_eq_mul,
    nsmul_eq_mul]
  simp [sharp_dir u hu]
  ring

private theorem sharp_grad (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (y : Vec 2) :
    grad (paraSharp u) y = vec2 (sx u y) (sv u y) := by
  ext i
  change fderiv ℝ (paraSharp u) y (EuclideanSpace.single i 1) = _
  rw [sharp_dir u hu]
  fin_cases i <;> norm_num [vec2, EuclideanSpace.single, PiLp.single_apply]

private theorem dsv (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (zero : u 0 = 0) (w : Vec 2) :
    fderiv ℝ (sv u) 0 w = 2 * w 1 := by
  have du := hu.differentiable (by simp)
  unfold sv
  simp (disch := fun_prop) only [fderiv_fun_add,fderiv_fun_mul,fderiv_fun_pow,db u hu,dcoord,
    add_apply,smul_apply,smul_eq_mul,nsmul_eq_mul,cval]
  simp [zero]

private theorem sharp_hess (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (zero : u 0 = 0) :
    hess (paraSharp u) 0 (vec2 0 1) (vec2 0 1) = 2 := by
  simp only [hess, sharp_dir u hu]
  change fderiv ℝ (fun y => sx u y * 0 + sv u y * 1) 0 (vec2 0 1) = 2
  simp [dsv u hu zero, vec2]

private theorem height_hess (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (zero : u 0 = 0) :
    hess (paraHeight u) 0 (vec2 0 1) (vec2 0 1) = 1 := by
  have du := hu.differentiable (by simp)
  have ds : Differentiable ℝ (paraSharp u) := by unfold paraSharp factor; fun_prop
  have dv : Differentiable ℝ (sv u) := by unfold sv; fun_prop
  simp only [hess, height_dir u hu]
  change fderiv ℝ (fun y => -(deriv u (y 0) * 0) - 1 +
    (paraSharp u y - 2) * (sx u y * 0 + sv u y * 1)) 0 (vec2 0 1) = 1
  simp only [mul_zero, neg_zero, zero_sub, mul_one, zero_add]
  simp (disch := fun_prop) only [fderiv_fun_add,fderiv_fun_mul,fderiv_fun_sub,add_apply,
    smul_apply,smul_eq_mul]
  norm_num [sharp_dir u hu, paraSharp, sv, sx, factor, vec2, zero]

private theorem log_slope (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (zero : u 0 = 0)
    (D : Data 2 0) (hs : D.s = paraSharp u) :
    fderiv ℝ (fun y => Real.log (Flat.slope D y)) 0 (vec2 1 0) = 0 := by
  let Q := fun y => (sx u y)^2 + (sv u y)^2
  have heq : (fun y => Real.log (Flat.slope D y)) = fun y => (1/2:ℝ) * Real.log (Q y) := by
    funext y
    have H : (Flat.slope D y)^2 = Q y := by
      rw [Flat.slope, hs, sharp_grad u hu, EuclideanSpace.real_norm_sq_eq]
      simp [vec2, Fin.sum_univ_succ, Q]
    rw [← H, Real.log_pow]; norm_num; ring
  have du := hu.differentiable (by simp)
  have dd := (contDiff_infty_iff_deriv.mp hu).2.differentiable (by simp)
  have dx : Differentiable ℝ (sx u) := by unfold sx factor; fun_prop
  have dv : Differentiable ℝ (sv u) := by unfold sv; fun_prop
  have dq : DifferentiableAt ℝ Q 0 := by dsimp [Q]; fun_prop
  have qpos : Q 0 ≠ 0 := by norm_num [Q, sx, sv, zero]
  rw [heq, (dq.hasFDerivAt.log qpos |>.const_mul (1/2:ℝ)).fderiv]
  dsimp only [Q]
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_pow, add_apply, smul_apply,
    smul_eq_mul, nsmul_eq_mul]
  norm_num [dsv u hu zero, sx, sv, zero, vec2]

theorem para_origin_jets (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (zero : u 0 = 0)
    (one : deriv u 0 = 1) (D : Data 2 0) (hs : D.s = paraSharp u) (hh : hV D = paraHeight u) :
    grad D.s 0 = vec2 0 1 ∧ Flat.slope D 0 = 1 ∧ sigma2 D 0 = 2 ∧ flowField D 0 = vec2 1 0 ∧
    hess D.s 0 (vec2 0 1) (vec2 0 1) = 2 ∧ hess (hV D) 0 (vec2 0 1) (vec2 0 1) = 1 ∧
    fderiv ℝ (fun y => Real.log (Flat.slope D y)) 0 (flowField D 0) = 0 := by
  have g : grad D.s 0 = vec2 0 1 := by rw [hs,sharp_grad u hu]; simp [sx,sv,zero]
  have h : grad (hV D) 0 = vec2 (-1) (-1) := by
    rw [hh]; ext i
    change fderiv ℝ (paraHeight u) 0 (EuclideanSpace.single i 1) = _
    rw [height_dir u hu]
    fin_cases i <;> norm_num [paraSharp, factor, zero, one, vec2, EuclideanSpace.single, PiLp.single_apply]
  have nr : ‖vec2 0 1‖^2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; norm_num [vec2, Fin.sum_univ_succ]
  have sl : Flat.slope D 0 = 1 := by unfold Flat.slope; rw [g]; nlinarith only [nr, norm_nonneg (vec2 0 1)]
  have sg : sigma2 D 0 = 2 := by
    rw [sigma2, sl, b, g, h, EuclideanSpace.inner_eq_star_dotProduct]
    norm_num [vec2, dotProduct, Fin.sum_univ_succ]
  have field : flowField D 0 = vec2 1 0 := by
    rw [flowField,h,sg,g]
    ext i; fin_cases i <;> norm_num [vec2]
  exact ⟨g, sl, sg, field, hs ▸ sharp_hess u hu zero, hh ▸ height_hess u hu zero,
    field ▸ log_slope u hu zero D hs⟩

theorem para_flow_and_rate (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (zero : u 0 = 0)
    (one : deriv u 0 = 1) (D : Data 2 0) (hs : D.s = paraSharp u) (hh : hV D = paraHeight u)
    (dom : 0 ∈ D.openSet) (cubic : phi D 0 = 0) (quartic : psiEff D 0 = 0) :
    flowField D 0 = vec2 1 0 ∧ sigma2 D 0 = 2 ∧ kappa D 0 = -1 ∧
      ∃ (T : ℝ) (Y : ℝ → Vec 2), 0 < T ∧ Y 0 = 0 ∧ Flow D T Y := by
  obtain ⟨g, sl, sg, field, hS, hH, drift⟩ := para_origin_jets u hu zero one D hs hh
  refine ⟨field, sg, ?_, exists_flow_arc D 0 dom ?_ (by rw [sl]; norm_num) (by rw [sg]; norm_num)⟩
  · simp only [kappa, sl, inv_one, one_smul, g, sg, hS, hH, cubic, quartic, drift]
    norm_num
  · norm_num [hs, paraSharp, factor, zero]

#print axioms para_origin_jets
#print axioms para_flow_and_rate
end EoS.R5.ParabolicTilt

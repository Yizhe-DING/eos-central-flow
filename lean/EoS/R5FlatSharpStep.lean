module

public import EoS.R5FlatSpectrum
public import EoS.R5FlatFlow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.SharpStep
open Set Filter
open scoped ContDiff Topology

variable {m q : ℕ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Ambient directional derivative in a fixed Cartesian direction. -/
def dir (f : V → ℝ) (u p : V) := fderiv ℝ f p u

theorem smooth_dir {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (u : V) :
    ContDiff ℝ ∞ (dir f u) :=
  (hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const

theorem second_dir {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (p u w : V) :
    dir (dir f u) w p = fderiv ℝ (fderiv ℝ f) p w u := by
  have H := ((hf.fderiv_right (by simp : (∞ : WithTop ℕ∞)+1 ≤ ∞)).differentiable
    (by simp) p).hasFDerivAt.clm_apply (hasFDerivAt_const u p)
  unfold dir
  rw [H.fderiv]
  simp

theorem commute {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (u w : V) :
    dir (dir f u) w = dir (dir f w) u := by
  funext p
  rw [second_dir hf, second_dir hf]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem slice_normal {f : Pt m q → ℝ} (hf : ContDiff ℝ ∞ f)
    (y : Vec m) (x v : Vec (q+1)) :
    dir (fun z => f (y,z)) v x = dir f (0,v) (y,x) := by
  have H := ((hf.differentiable (by simp)) (y,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const y x).prodMk (hasFDerivAt_id x))
  simpa [dir,Function.comp_def] using congrArg (fun l : _ →L[ℝ] ℝ => l v) H.fderiv

theorem slice_tangent {f : Pt m q → ℝ} (hf : ContDiff ℝ ∞ f)
    (y v : Vec m) (x : Vec (q+1)) :
    dir (fun z => f (z,x)) v y = dir f (v,0) (y,x) := by
  have P : HasFDerivAt (fun z : Vec m => (z,x))
      ((ContinuousLinearMap.id ℝ _).prod (0 : Vec m →L[ℝ] Vec (q+1))) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const x y)
  have H := ((hf.differentiable (by simp)) (y,x)).hasFDerivAt.comp y P
  simpa [dir,Function.comp_def] using congrArg (fun l : _ →L[ℝ] ℝ => l v) H.fderiv

def ray (D : Data m q) (u : Vec (q+1)) (y : Vec m) :=
  dir (dir D.g (0,u)) (0,u) (y,0)

private theorem ray_smooth (D : Data m q) (u : Vec (q+1)) : ContDiff ℝ ∞ (ray D u) :=
  (smooth_dir (smooth_dir D.smoothG _) _).comp (contDiff_id.prodMk contDiff_const)

theorem ray_form (D : Data m q) (u : Vec (q+1)) (y : Vec m) :
    ray D u y = inner ℝ (Spectrum.hessian D y u) u := by
  have hf : ContDiff ℝ ∞ (fun x => D.g (y,x)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  rw [Spectrum.hessian_inner, ← second_dir hf]
  have H : dir (fun x => D.g (y,x)) u = fun x => dir D.g (0,u) (y,x) :=
    funext (fun x => slice_normal D.smoothG y x u)
  rw [H, slice_normal (smooth_dir D.smoothG _)]
  rfl

private theorem symm (D : Data m q) (y : Vec m) (v w : Vec (q+1)) :
    inner ℝ (Spectrum.hessian D y v) w = inner ℝ (Spectrum.hessian D y w) v := by
  rw [Spectrum.hessian_inner,Spectrum.hessian_inner]
  have sm : ContDiff ℝ ∞ (fun x => D.g (y,x)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  exact sm.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem ray_le (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) (u : Vec (q+1)) :
    ray D u y ≤ D.s y * ‖u‖^2 := by
  let v := D.v y
  let a := inner ℝ v u
  let w := u - a • v
  have unit : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq,D.unit y hy]; norm_num
  have orth : inner ℝ v w = 0 := by
    simp only [w,inner_sub_right,real_inner_smul_right,unit,mul_one,a,sub_self]
  have spl : u = a • v + w := by simp [w]
  have eig : Spectrum.hessian D y v = D.s y • v := (Spectrum.hessian_eq D y v).trans (D.eig y hy)
  have sw : inner ℝ (Spectrum.hessian D y w) v = 0 := by
    rw [symm,eig,real_inner_smul_left,orth,mul_zero]
  have energy : ray D u y = a^2 * D.s y + inner ℝ (Spectrum.hessian D y w) w := by
    rw [ray_form, spl, map_add, map_smul, eig, inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left,real_inner_smul_right,orth,unit,sw]
    ring
  have size : ‖u‖^2 = a^2 + ‖w‖^2 := by
    rw [spl,norm_add_sq_real,real_inner_smul_left,orth,norm_smul,D.unit y hy,
      Real.norm_eq_abs,mul_one,sq_abs]
    ring
  have upper := (D.stable y hy w orth).2
  rw [← Spectrum.hessian_eq] at upper
  rw [energy,size]
  nlinarith [mul_le_mul_of_nonneg_right (D.top_sep y hy).le (sq_nonneg ‖w‖)]

/-- The eigenvector at the base point stays fixed in the differentiation.
The orientation supplied by Data may change discontinuously. -/
theorem ray_derivative (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    fderiv ℝ (ray D (D.v y)) y = fderiv ℝ D.s y := by
  let u := D.v y
  have at_y : ray D u y = D.s y := by
    rw [ray_form,Spectrum.hessian_eq,D.eig y hy,real_inner_smul_left,
      real_inner_self_eq_norm_sq,D.unit y hy]; ring
  have contact : IsLocalMin (fun z => D.s z - ray D u z) y := by
    filter_upwards [D.isOpen.mem_nhds hy] with z hz
    have H := ray_le D z hz u
    rw [D.unit y hy] at H
    change D.s y - ray D u y ≤ D.s z - ray D u z
    rw [at_y]
    nlinarith
  have dz := contact.fderiv_eq_zero
  rw [fderiv_fun_sub ((D.smoothS.contDiffAt (D.isOpen.mem_nhds hy)).differentiableAt (by simp))
    ((ray_smooth D u).differentiable (by simp) y)] at dz
  exact (sub_eq_zero.mp dz).symm

/-- All purely tangential and first mixed jets of the horizontal gradient
vanish along the flat valley. -/
theorem tangent_zero (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) (l : Vec m) :
    dir D.g (l,0) (y,0) = 0 := by
  rw [← slice_tangent D.smoothG]
  have zero : (fun z => D.g (z,0)) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [D.isOpen.mem_nhds hy] with z hz
    exact (D.flat z hz).1
  unfold dir
  rw [zero.fderiv_eq]
  simp

theorem tangent_normal_zero (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet)
    (l : Vec m) (u : Vec (q+1)) :
    dir (dir D.g (l,0)) (0,u) (y,0) = 0 := by
  rw [commute D.smoothG, ← slice_tangent (smooth_dir D.smoothG _)]
  have zero : (fun z => dir D.g (0,u) (z,0)) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [D.isOpen.mem_nhds hy] with z hz
    rw [← slice_normal D.smoothG]
    change fderiv ℝ _ _ u = 0
    rw [← grad_pairing, (D.flat z hz).2, inner_zero_left]
  change fderiv ℝ (fun z => dir D.g (0,u) (z,0)) y l = 0
  rw [zero.fderiv_eq]
  simp

/-- The horizontal gradient's second derivative along the critical axis is
the gradient of sharpness, with neither an orientation nor its derivative. -/
theorem tangent_normal_two (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) (l : Vec m) :
    let v := D.v y
    dir (dir (dir D.g (l,0)) (0,v)) (0,v) (y,0) = dir D.s l y := by
  dsimp only
  rw [commute D.smoothG (l,0) (0,D.v y),
    commute (smooth_dir D.smoothG (0,D.v y)) (l,0) (0,D.v y),
    ← slice_tangent (smooth_dir (smooth_dir D.smoothG _) _)]
  change fderiv ℝ (ray D (D.v y)) y l = fderiv ℝ D.s y l
  rw [ray_derivative D y hy]

/-- Exact Euclidean GD tangent displacement in an arbitrary fixed direction. -/
theorem gd_tangent (D : Data m q) (ε : ℝ) (y l : Vec m) (x : Vec (q+1)) :
    inner ℝ l ((gd D ε (y,x)).1 - y) =
      -(dir D.g (l,0) (y,x) + ε*dir D.h (l,0) (y,x)) := by
  change inner ℝ l ((y-grad (fun z => loss D ε (z,x)) y)-y) = _
  rw [sub_sub_cancel_left,inner_neg_right,real_inner_comm,grad_pairing,
    ← slice_tangent D.smoothG, ← slice_tangent D.smoothH]
  have sg : ContDiff ℝ ∞ (fun z => D.g (z,x)) := D.smoothG.comp (contDiff_id.prodMk contDiff_const)
  have sh : ContDiff ℝ ∞ (fun z => D.h (z,x)) := D.smoothH.comp (contDiff_id.prodMk contDiff_const)
  unfold loss dir
  rw [fderiv_fun_add ((sg.differentiable (by simp)) _) (((sh.differentiable (by simp)) _).const_mul ε),
    fderiv_const_mul ((sh.differentiable (by simp)) _) ε]
  rfl

#print axioms ray_derivative
#print axioms tangent_zero
#print axioms tangent_normal_zero
#print axioms tangent_normal_two
#print axioms gd_tangent

end EoS.R5.Flat.SharpStep

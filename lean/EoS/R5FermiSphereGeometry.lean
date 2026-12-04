module
public import EoS.R5FermiCoreStatement
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Goal: stereographic coordinates at the experiment's initial point.
Progress: explicit conformal metric and radial frame. Next: use the tube
inverse at the origin and construct its physical losses. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.SphereWitness
open Flat (Vec Pt)
open Flat.Witness (vec2 vec3)
open scoped ContDiff

abbrev coord {n : ℕ} (i : Fin n) : Vec n →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
@[local simp] theorem coord_apply {n} (i : Fin n) (v : Vec n) : coord i v = v i := rfl

def den (y : Vec 2) := 1 + (y 0)^2 + (y 1+1/3)^2
theorem den_pos (y : Vec 2) : 0 < den y := by unfold den; positivity

def sphere (y : Vec 2) := vec3 (2*(den y)⁻¹-1) (2*y 0*(den y)⁻¹) (2*(y 1+1/3)*(den y)⁻¹)
def weight (y : Vec 2) := (2/den y)^2

theorem smooth_den : ContDiff ℝ ∞ den := by unfold den; fun_prop
theorem smooth_weight : ContDiff ℝ ∞ weight := by
  unfold weight
  exact ((contDiff_const.div smooth_den (fun y => (den_pos y).ne')).pow 2)
theorem smooth_sphere : ContDiff ℝ ∞ sphere := by
  have iv := smooth_den.inv (fun y => (den_pos y).ne')
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (contDiff_const.mul iv).sub contDiff_const
  · exact (contDiff_const.mul (coord (n:=2) 0).contDiff).mul iv
  · exact (contDiff_const.mul ((coord (n:=2) 1).contDiff.add contDiff_const)).mul iv

theorem inner2 (u v : Vec 2) : inner ℝ u v = u 0*v 0+u 1*v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct,Fin.sum_univ_succ]; ring
theorem inner3 (u v : Vec 3) : inner ℝ u v = u 0*v 0+u 1*v 1+u 2*v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct,Fin.sum_univ_succ]; ring

theorem unit_sphere (y : Vec 2) : ‖sphere y‖=1 := by
  have h : inner ℝ (sphere y) (sphere y) = 1 := by
    rw [inner3]; dsimp [sphere,vec3]
    field_simp [(den_pos y).ne']; unfold den; ring
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (sphere y)]

theorem sphere_zero : sphere 0 = vec3 (4/5) 0 (3/5) := by
  ext i; fin_cases i <;> norm_num [sphere,den,vec3]

def dden (y : Vec 2) := (2*y 0) • coord (n:=2) 0 + (2*(y 1+1/3)) • coord 1

theorem deriv_den (y : Vec 2) : HasFDerivAt den (dden y) y := by
  have d0 := (coord (n:=2) 0).hasFDerivAt (x:=y)
  have d1 := ((coord (n:=2) 1).hasFDerivAt (x:=y)).add_const (1/3 : ℝ)
  change HasFDerivAt ((fun x : Vec 2 => 1+(x 0)^2) + fun x => (x 1+1/3)^2) _ y
  simpa [dden,two_mul,add_assoc,add_comm,add_left_comm] using (((d0.pow 2).const_add 1).add (d1.pow 2))

theorem dden_apply (y u : Vec 2) : dden y u = 2*y 0*u 0+2*(y 1+1/3)*u 1 := rfl

/-- The derivative of the positive first-coordinate stereographic chart. -/
theorem deriv_sphere (y u : Vec 2) : fderiv ℝ sphere y u =
    vec3 ((-2)*(dden y u)/(den y)^2)
      ((2*u 0*den y-2*y 0*(dden y u))/(den y)^2)
      ((2*u 1*den y-2*(y 1+1/3)*(dden y u))/(den y)^2) := by
  have H (i : Fin 3) := (coord i).hasFDerivAt.comp y (smooth_sphere.differentiable (by simp) y).hasFDerivAt
  have invd := (hasFDerivAt_inv (den_pos y).ne').comp y (deriv_den y)
  have h0 := (invd.const_mul 2).sub_const 1
  have h1 := (((coord (n:=2) 0).hasFDerivAt (x:=y)).const_mul 2).mul invd
  have h2 := ((((coord (n:=2) 1).hasFDerivAt (x:=y)).add_const (1/3 : ℝ)).const_mul 2).mul invd
  ext i
  change (coord i) (fderiv ℝ sphere y u) = _
  fin_cases i
  · have eq := congrArg (fun L : Vec 2 →L[ℝ] ℝ => L u) ((H 0).unique h0)
    simpa [vec3,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using eq
  · have eq := congrArg (fun L : Vec 2 →L[ℝ] ℝ => L u) ((H 1).unique h1)
    simp [vec3] at eq ⊢; rw [eq]; field_simp [(den_pos y).ne']; ring
  · have eq := congrArg (fun L : Vec 2 →L[ℝ] ℝ => L u) ((H 2).unique h2)
    simp [vec3] at eq ⊢; rw [eq]; field_simp [(den_pos y).ne']; ring

theorem conformal (y u v : Vec 2) :
    inner ℝ (fderiv ℝ sphere y u) (fderiv ℝ sphere y v) = weight y * inner ℝ u v := by
  simp only [deriv_sphere,inner3,inner2]; simp only [dden_apply]; dsimp [vec3,weight]; field_simp [(den_pos y).ne']
  dsimp [den]; ring

theorem tangent_normal (y u : Vec 2) : inner ℝ (fderiv ℝ sphere y u) (sphere y) = 0 := by
  rw [deriv_sphere,inner3]; rw [dden_apply]; dsimp [sphere,vec3]; field_simp [(den_pos y).ne']
  dsimp [den]; ring

theorem norm_one_dim (ξ : Vec 1) : ‖ξ‖=|ξ 0| := by
  simp [EuclideanSpace.norm_eq,Real.norm_eq_abs,Real.sqrt_sq_eq_abs]

def frame (y : Vec 2) : Vec 1 →ₗᵢ[ℝ] Vec 3 where
  __ := ((coord (n:=1) 0).smulRight (sphere y)).toLinearMap
  norm_map' ξ := by change ‖ξ 0 • sphere y‖ = _; simp [norm_smul,unit_sphere,norm_one_dim]

theorem smooth_frame : ContDiff ℝ ∞ (fun y => (frame y).toContinuousLinearMap) := by
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Vec 1) (Vec 3) (coord 0)).contDiff.comp smooth_sphere)

def tube (p : Pt 2 0) : Vec 3 := (1+p.2 0) • sphere p.1

theorem smooth_tube : ContDiff ℝ ∞ tube := by
  unfold tube
  exact (contDiff_const.add ((coord 0).contDiff.comp contDiff_snd)).smul
    (smooth_sphere.comp contDiff_fst)

theorem tube_deriv_zero (p : Pt 2 0) : fderiv ℝ tube 0 p = vec3
    (-(27/25)*p.1 1 + (4/5)*p.2 0) ((9/5)*p.1 0) ((36/25)*p.1 1 + (3/5)*p.2 0) := by
  have ds := (smooth_sphere.differentiable (by simp) 0).hasFDerivAt.comp (0 : Pt 2 0) (ContinuousLinearMap.fst ℝ (Vec 2) (Vec 1)).hasFDerivAt
  have dr := ((coord (n:=1) 0).hasFDerivAt.comp (0 : Pt 2 0) (ContinuousLinearMap.snd ℝ (Vec 2) (Vec 1)).hasFDerivAt).const_add 1
  have eq := congrArg (fun L : Pt 2 0 →L[ℝ] Vec 3 => L p) (dr.smul ds).fderiv
  change fderiv ℝ tube 0 p = _ at eq
  rw [eq]
  change (1+(0 : ℝ)) • fderiv ℝ sphere 0 p.1 + p.2 0 • sphere 0 = _
  rw [deriv_sphere,sphere_zero]
  ext i; fin_cases i <;> norm_num [vec3,den,dden_apply] <;> ring

theorem tube_equiv : ∃ L : Pt 2 0 ≃L[ℝ] Vec 3, HasFDerivAt tube (L : _ →L[ℝ] _) 0 := by
  let J := fderiv ℝ tube (0 : Pt 2 0)
  let invJ (z : Vec 3) : Pt 2 0 := (vec2 ((5/9)*z 1) ((-1/3)*z 0 + (4/9)*z 2),
    WithLp.toLp 2 ![(4/5)*z 0 + (3/5)*z 2])
  have left : Function.LeftInverse invJ J := by
    intro p
    rw [show J p = _ from tube_deriv_zero p]
    apply Prod.ext
    · ext i; fin_cases i <;> norm_num [invJ,vec3,vec2] <;> ring
    · ext i; fin_cases i; norm_num [invJ,vec3]; ring
  have right : Function.RightInverse invJ J := by
    intro z; rw [show J (invJ z) = _ from tube_deriv_zero (invJ z)]
    ext i; fin_cases i <;> norm_num [invJ,vec3,vec2] <;> ring
  exact ⟨(LinearEquiv.ofBijective J.toLinearMap ⟨left.injective,right.surjective⟩).toContinuousLinearEquiv,
    (smooth_tube.differentiable (by simp) 0).hasFDerivAt⟩

end EoS.R5.FermiCore.SphereWitness

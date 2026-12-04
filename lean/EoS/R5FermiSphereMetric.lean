module
public import EoS.R5FermiSphereLoss

/-! At the point (4/5,0,3/5), the stereographic metric is conformal, with
nonconstant conformal factor. Compute its Christoffel contribution to the
Hessian, its projected velocity, and the normal variance. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.SphereWitness
open Flat (Vec Pt)
open Flat.Witness (vec2 vec3)
open scoped ContDiff

theorem weight_pos (y : Vec 2) : 0 < weight y := sq_pos_of_pos (div_pos (by norm_num) (den_pos _))

def metric (U : Set (Vec 2)) : Robust.Metric 2 U where
  gram y := (Units.mk0 (weight y) (weight_pos y).ne') • ContinuousLinearEquiv.refl ℝ (Vec 2)
  smooth := (smooth_weight.smul (contDiff_const (c:=ContinuousLinearMap.id ℝ (Vec 2)))).contDiffOn
  symm _ _ u v := by simp [real_inner_smul_right,real_inner_smul_left]
  pos y _ u hu := by
    simpa [real_inner_smul_right,real_inner_self_eq_norm_sq] using
      mul_pos (weight_pos y) (sq_pos_of_pos (norm_pos_iff.mpr hu))

theorem pairing (U : Set (Vec 2)) (y u v : Vec 2) :
    Robust.pairing (metric U) y u v = weight y * inner ℝ u v := by
  simp [Robust.pairing,metric,real_inner_smul_right]

theorem gramInv (U : Set (Vec 2)) (y v : Vec 2) : ((metric U).gram y).symm v =
    (weight y)⁻¹ • v := rfl

theorem sharp_jet (u : Vec 2) : fderiv ℝ sharp 0 u = (36/25)*u 1 := by
  have h := (((coord (n:=3) 2).hasFDerivAt.comp (0 : Vec 2) (smooth_sphere.differentiable (by simp) _).hasFDerivAt).const_add 2).sub_const (3/5 : ℝ)
  change fderiv ℝ (fun y : Vec 2 => 2+((coord 2) ∘ sphere) y-3/5) 0 u = _
  have H := congrArg (fun L : Vec 2 →L[ℝ] ℝ => L u) h.fderiv
  change fderiv ℝ _ 0 u = _ at H
  calc _ = _ := H
       _ = _ := by norm_num [deriv_sphere,den,dden_apply,vec3,coord]; ring

theorem tilt_jet (u : Vec 2) : fderiv ℝ tilt 0 u = -(36/25)*u 0-(36/25)*u 1 := by
  have d := (smooth_sphere.differentiable (by simp) (0 : Vec 2)).hasFDerivAt
  have d2 := (coord (n:=3) 2).hasFDerivAt.comp _ d
  have d1 := (coord (n:=3) 1).hasFDerivAt.comp _ d
  have h := ((d2.sub_const (3/5 : ℝ)).neg.sub (d1.const_mul (4/5 : ℝ)))
  change fderiv ℝ ((fun y : Vec 2 => -(((coord 2) ∘ sphere) y-3/5)) - fun y => (4/5)*((coord 1) ∘ sphere) y) 0 u = _
  have H := congrArg (fun L : Vec 2 →L[ℝ] ℝ => L u) h.fderiv
  change fderiv ℝ _ 0 u = _ at H
  calc _ = _ := H
       _ = _ := by norm_num [deriv_sphere,den,dden_apply,vec3,coord]; ring

theorem weight_jet (u : Vec 2) : fderiv ℝ weight 0 u = -(486/125)*u 1 := by
  have invd := (hasFDerivAt_inv (den_pos 0).ne').comp 0 (deriv_den 0)
  have h := (invd.const_mul 2).pow 2
  change fderiv ℝ (fun y : Vec 2 => (2/den y)^2) 0 u = _
  simp_rw [div_eq_mul_inv]
  have H := congrArg (fun L : Vec 2 →L[ℝ] ℝ => L u) h.fderiv
  calc _ = _ := H
       _ = _ := by norm_num [den,dden_apply]; ring

theorem grad_sharp : Flat.grad sharp 0 = vec2 0 (36/25) := by
  ext i; change fderiv ℝ sharp 0 _ = _; rw [sharp_jet]
  fin_cases i <;> norm_num [EuclideanSpace.single,PiLp.single_apply,vec2]
theorem grad_tilt : Flat.grad tilt 0 = vec2 (-(36/25)) (-(36/25)) := by
  ext i; change fderiv ℝ tilt 0 _ = _; rw [tilt_jet]
  fin_cases i <;> norm_num [EuclideanSpace.single,PiLp.single_apply,vec2]

def east := vec2 1 0

theorem christoffel (U : Set (Vec 2)) :
    Robust.christoffelDiag (metric U) 0 east = vec2 0 (3/5) := by
  have wt : weight 0 = 81/25 := by norm_num [weight,den]
  have ci : inner ℝ east east = 1 := by rw [inner2]; norm_num [east,vec2]
  have gram : (fun y : Vec 2 => (metric U).gram y east) = fun y => weight y • east := rfl
  have R := (smooth_weight.differentiable (by simp) (0 : Vec 2)).hasFDerivAt.smul_const east
  have a : fderiv ℝ (fun z => (metric U).gram z east) 0 east = 0 := by
    rw [gram,R.fderiv]; simp [weight_jet,east,vec2]
  have eq : (fun z => Robust.pairing (metric U) z east east) = weight := by
    funext y; rw [pairing,ci,mul_one]
  have b : Flat.grad weight 0 = vec2 0 (-(486/125)) := by
    ext i; change fderiv ℝ weight 0 _ = _; rw [weight_jet]; fin_cases i <;> norm_num [EuclideanSpace.single,PiLp.single_apply,vec2]
  rw [Robust.christoffelDiag,a,eq,b,gramInv,wt]
  ext i; fin_cases i <;> norm_num [vec2]

theorem physical_origin (D : Robust.Data 2 0) (hm : D.metric = metric D.flat.openSet)
    (hs : D.flat.s = sharp) (hh : Flat.hV D.flat = tilt) :
    Robust.slope D 0 = 4/5 ∧ Robust.sigma2 D 0 = 2 ∧ Robust.flowField D 0 = vec2 (4/9) 0 := by
  have wt : weight 0 = 81/25 := by norm_num [weight,den]
  have sg : Robust.metricGrad D.metric D.flat.s 0 = vec2 0 (4/9) := by
    rw [Robust.metricGrad, hm, hs, grad_sharp, gramInv, wt]
    ext i; fin_cases i <;> norm_num [vec2]
  have hg : Robust.metricGrad D.metric (Flat.hV D.flat) 0 = vec2 (-(4/9)) (-(4/9)) := by
    rw [Robust.metricGrad, hm, hh, grad_tilt, gramInv, wt]
    ext i; fin_cases i <;> norm_num [vec2]
  have sl : Robust.slope D 0 = 4/5 := by
    unfold Robust.slope
    dsimp only
    rw [sg, hm, pairing, wt, inner2]
    norm_num [vec2,Real.sqrt_div]
  have sig : Robust.sigma2 D 0 = 2 := by
    rw [Robust.sigma2, sl, Robust.b, sg, hg, hm, pairing, wt, inner2]
    norm_num [vec2]
  refine ⟨sl, sig, ?_⟩
  rw [Robust.flowField,hg,sig,sg]
  ext i; fin_cases i <;> norm_num [vec2]

theorem metric_ne_id (U : Set (Vec 2)) : (metric U).gram 0 ≠ ContinuousLinearEquiv.refl ℝ (Vec 2) := by
  intro eq
  have h := congrArg (fun L : Vec 2 ≃L[ℝ] Vec 2 => L east 0) eq
  change weight 0 * (east 0) = east 0 at h
  norm_num [east, vec2, weight, den] at h

theorem hessian_diff (U : Set (Vec 2)) :
    Robust.metricHessDiag (metric U) sharp 0 east ≠ Flat.hess sharp 0 east east := by
  rw [Robust.metricHessDiag, christoffel, sharp_jet]
  norm_num [vec2]

#print axioms physical_origin
#print axioms hessian_diff
end EoS.R5.FermiCore.SphereWitness

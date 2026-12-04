module
public import EoS.R5ParabolicArclength
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Normed.Operator.Banach

/-! Geometry of the arclength parabolic cylinder. The normal is the upward
unit normal. The tube differential at the origin identifies the tangent
and normal coordinates with the three ambient axes. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ParabolicTilt
open Flat (Vec Pt)
open Flat.Witness (vec2 vec3)
open scoped ContDiff

abbrev coord {n : ℕ} (i : Fin n) : Vec n →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
@[local simp] theorem coord_apply {n : ℕ} (i : Fin n) (y : Vec n) : coord i y = y i := rfl

@[local fun_prop] theorem co_smooth {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (fun y : Vec n => y i) :=
  (coord i).contDiff

def abscissa (y : Vec 2) := inverseArc (y 0)
def position (y : Vec 2) := vec3 (abscissa y) (y 1) ((abscissa y)^2/2)
def unitNormal (y : Vec 2) :=
  vec3 (-(abscissa y) / curveSpeed (abscissa y)) 0 (1 / curveSpeed (abscissa y))

def tubeMap (p : Pt 2 0) : Vec 3 := position p.1 + (p.2 0) • unitNormal p.1

@[simp] theorem abscissa_zero : abscissa 0 = 0 := by simp [abscissa]
@[fun_prop] theorem abscissa_smooth : ContDiff ℝ ∞ abscissa := inverseArc_smooth.comp (coord 0).contDiff
@[fun_prop] theorem position_smooth : ContDiff ℝ ∞ position := by
  apply (contDiff_piLp 2).mpr; intro i; fin_cases i <;> dsimp [position, vec3] <;> fun_prop
@[fun_prop] theorem unitNormal_smooth : ContDiff ℝ ∞ unitNormal := by
  apply (contDiff_piLp 2).mpr; intro i; fin_cases i <;> dsimp [unitNormal, vec3] <;>
    fun_prop (disch := intro x; exact (curveSpeed_pos _).ne')
@[fun_prop] theorem tubeMap_smooth : ContDiff ℝ ∞ tubeMap := by unfold tubeMap; fun_prop

theorem normal_unit (y : Vec 2) : ‖unitNormal y‖ = 1 := by
  have hn := curveSpeed_pos (abscissa y)
  have he := curveSpeed_sq (abscissa y)
  have hh : ‖unitNormal y‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [unitNormal, vec3, Fin.sum_univ_succ]
    field_simp; nlinarith only [he]
  nlinarith [norm_nonneg (unitNormal y)]

theorem fiber_norm (x : Vec 1) : ‖x‖ = |x 0| := by
  have h := EuclideanSpace.real_norm_sq_eq x
  simp at h
  nlinarith [norm_nonneg x, abs_nonneg (x 0), sq_abs (x 0)]

def normalFrame (y : Vec 2) : Vec 1 →ₗᵢ[ℝ] Vec 3 where
  toLinearMap := ((coord 0).smulRight (unitNormal y)).toLinearMap
  norm_map' x := by change ‖x 0 • unitNormal y‖ = ‖x‖; rw [norm_smul,normal_unit,mul_one,fiber_norm,Real.norm_eq_abs]

theorem normalFrame_smooth : ContDiff ℝ ∞ (fun y => (normalFrame y).toContinuousLinearMap) := by
  change ContDiff ℝ ∞ (fun y => (coord 0).smulRight (unitNormal y))
  exact contDiff_const.smulRight unitNormal_smooth

theorem abscissa_derivative (y : Vec 2) : HasFDerivAt abscissa
    ((curveSpeed (abscissa y))⁻¹ • coord 0) y := by
  exact (inverseArc_derivative (y 0)).comp_hasFDerivAt y
    (coord 0).hasFDerivAt

theorem dPosition (y u : Vec 2) : fderiv ℝ position y u =
    vec3 ((curveSpeed (abscissa y))⁻¹ * u 0) (u 1)
      (abscissa y*((curveSpeed (abscissa y))⁻¹ * u 0)) := by
  let p := (position_smooth.differentiable (by simp) y).hasFDerivAt
  have co (i : Fin 3) := (coord i).hasFDerivAt.comp y p
  have c0 := abscissa_derivative y
  have c2 := (c0.mul c0).mul_const (1/2 : ℝ)
  ext i
  fin_cases i
  · have eq := (co 0).unique c0
    exact congrArg (fun l : Vec 2 →L[ℝ] ℝ => l u) eq
  · exact congrArg (fun l : Vec 2 →L[ℝ] ℝ => l u) ((co 1).unique ((coord 1).hasFDerivAt))
  · have d : HasFDerivAt ((coord (2 : Fin 3)) ∘ position) _ y :=
      c2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun p => by simp [position,vec3,div_eq_mul_inv,pow_two]))
    have eq := congrArg (fun l : Vec 2 →L[ℝ] ℝ => l u) ((co 2).unique d)
    simpa [vec3] using eq.trans (by simp; ring)

theorem position_orthogonal (y u : Vec 2) (w : Vec 1) :
    inner ℝ (fderiv ℝ position y u) (normalFrame y w) = 0 := by
  change inner ℝ (fderiv ℝ position y u) (w 0 • unitNormal y) = 0
  rw [real_inner_smul_right,dPosition,EuclideanSpace.inner_eq_star_dotProduct]
  apply mul_eq_zero_of_right
  simp [unitNormal,vec3,dotProduct,Fin.sum_univ_succ,div_eq_mul_inv]; ring

theorem position_induced (y u v : Vec 2) : inner ℝ u v =
    inner ℝ (fderiv ℝ position y u) (fderiv ℝ position y v) := by
  rw [dPosition,dPosition,EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  simp [vec3,dotProduct,Fin.sum_univ_succ]
  field_simp [(curveSpeed_pos (abscissa y)).ne']
  linear_combination (u 0*v 0)*(curveSpeed_sq (abscissa y))

theorem tube_derivative (v : Pt 2 0) :
    fderiv ℝ tubeMap 0 v = vec3 (v.1 0) (v.1 1) (v.2 0) := by
  let fstL := ContinuousLinearMap.fst ℝ (Vec 2) (Vec 1)
  let sndL := ContinuousLinearMap.snd ℝ (Vec 2) (Vec 1)
  have dp := (position_smooth.differentiable (by simp) (0 : Vec 2)).hasFDerivAt.comp
    (0 : Pt 2 0) fstL.hasFDerivAt
  have dn := (unitNormal_smooth.differentiable (by simp) (0 : Vec 2)).hasFDerivAt.comp
    (0 : Pt 2 0) fstL.hasFDerivAt
  have df := ((coord (0 : Fin 1)).hasFDerivAt.comp (0 : Pt 2 0) sndL.hasFDerivAt).smul dn
  have deriv := dp.add df
  change fderiv ℝ _ 0 v = _
  rw [show fderiv ℝ tubeMap 0 = _ from deriv.fderiv]
  change fderiv ℝ position 0 v.1 + ((0 : ℝ) • fderiv ℝ unitNormal 0 v.1 + v.2 0 • unitNormal 0) = _
  simp only [dPosition,zero_smul,zero_add]; ext i
  fin_cases i <;> simp [vec3,unitNormal]

def tubeDerivativeEquiv : Pt 2 0 ≃L[ℝ] Vec 3 :=
  ContinuousLinearEquiv.ofBijective (fderiv ℝ tubeMap 0)
    (LinearMap.ker_eq_bot.mpr (by
      intro p q eq
      have eq' : vec3 (p.1 0) (p.1 1) (p.2 0) = vec3 (q.1 0) (q.1 1) (q.2 0) := by
        change fderiv ℝ tubeMap 0 p = fderiv ℝ tubeMap 0 q at eq
        simpa only [tube_derivative] using eq
      have c0 := congrArg (fun z : Vec 3 => z 0) eq'
      have c1 := congrArg (fun z : Vec 3 => z 1) eq'
      have c2 := congrArg (fun z : Vec 3 => z 2) eq'
      apply Prod.ext
      · ext i; fin_cases i <;> assumption
      · ext i; fin_cases i; assumption))
    (LinearMap.range_eq_top.mpr (by
      intro z
      refine ⟨(vec2 (z 0) (z 1),EuclideanSpace.single 0 (z 2)),?_⟩
      change fderiv ℝ tubeMap 0 _ = _
      rw [tube_derivative]; ext i; fin_cases i <;> simp [vec2,vec3,EuclideanSpace.single]))

theorem tube_full_rank : HasFDerivAt tubeMap (tubeDerivativeEquiv : Pt 2 0 →L[ℝ] Vec 3) 0 :=
  (tubeMap_smooth.differentiable (by simp) _).hasFDerivAt

#print axioms tube_full_rank
#print axioms position_induced

end EoS.R5.ParabolicTilt

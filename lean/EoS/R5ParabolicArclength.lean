module
public import EoS.R5ParabolicTilt
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The global smooth inverse of parabolic arclength. This gives globally
smooth coordinate potentials while the physical tube will be restricted. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ParabolicTilt
open Filter
open scoped ContDiff

def curveSpeed (u : ℝ) : ℝ := Real.sqrt (1 + u^2)

theorem curveSpeed_pos (u : ℝ) : 0 < curveSpeed u := by unfold curveSpeed; positivity

@[simp] theorem curveSpeed_zero : curveSpeed 0 = 1 := by simp [curveSpeed]

theorem curveSpeed_sq (u : ℝ) : curveSpeed u ^2 = 1+u^2 := Real.sq_sqrt (by positivity)

@[fun_prop] theorem curveSpeed_smooth : ContDiff ℝ ∞ curveSpeed := by
  unfold curveSpeed
  exact (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun u => by positivity)

theorem arclength_derivative (u : ℝ) : HasDerivAt arclength (curveSpeed u) u :=
  (parabolic_tilt_witness.1 u).1

@[simp] theorem arclength_zero : arclength 0 = 0 := by simp [arclength]

theorem arclength_smooth : ContDiff ℝ ∞ arclength := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun u => (arclength_derivative u).differentiableAt,?_⟩
  rw [show deriv arclength = curveSpeed from funext (fun u => (arclength_derivative u).deriv)]
  exact curveSpeed_smooth

theorem arclength_surj : Function.Surjective arclength := by
  have hd : Differentiable ℝ arclength := fun u => (arclength_derivative u).differentiableAt
  have hlo (u : ℝ) : 1 ≤ deriv arclength u := by
    rw [(arclength_derivative u).deriv]; exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg u])
  apply hd.continuous.surjective
  · apply tendsto_atTop_mono' _ _ (tendsto_id (α := ℝ))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simpa using mul_sub_le_image_sub_of_le_deriv hd hlo hx
  · apply tendsto_atBot_mono' _ _ (tendsto_id (α := ℝ))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    simpa using mul_sub_le_image_sub_of_le_deriv hd hlo hx

def arclengthHomeomorph : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective arclength
    (strictMono_of_deriv_pos (fun u => (arclength_derivative u).deriv ▸ curveSpeed_pos u))
    arclength_surj).toHomeomorph

def inverseArc (s : ℝ) : ℝ := arclengthHomeomorph.symm s

@[simp] theorem inverseArc_arc (u : ℝ) : inverseArc (arclength u) = u :=
  arclengthHomeomorph.symm_apply_apply u

@[simp] theorem arc_inverseArc (s : ℝ) : arclength (inverseArc s) = s :=
  arclengthHomeomorph.apply_symm_apply s

@[simp] theorem inverseArc_zero : inverseArc 0 = 0 := by simpa using inverseArc_arc 0

@[fun_prop] theorem inverseArc_smooth : ContDiff ℝ ∞ inverseArc :=
  arclengthHomeomorph.contDiff_symm_deriv (fun u => (curveSpeed_pos u).ne')
    arclength_derivative arclength_smooth

theorem inverseArc_derivative (s : ℝ) : HasDerivAt inverseArc (curveSpeed (inverseArc s))⁻¹ s :=
  arclengthHomeomorph.toOpenPartialHomeomorph.hasDerivAt_symm (Set.mem_univ _)
    (curveSpeed_pos _).ne' (arclength_derivative _)

#print axioms inverseArc_derivative
end EoS.R5.ParabolicTilt

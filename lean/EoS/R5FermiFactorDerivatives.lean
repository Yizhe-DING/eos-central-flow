module
public import EoS.R5FermiSplitCriterion

/-! Goal: differentiate a local cubic factor in all weighted parameters.
Progress: signed parameter paths and chain rule. Next: compact cone bounds. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Fermi.Weighted
open Flat (Vec Pt)
open Filter Set
open scoped ContDiff Topology
variable {m q : ℕ}

private theorem factor_direction {v : Vec (q+1)} {p : ℝ × Param m q}
    {F : State m q → Vec m} {T : ℝ × Param m q → Vec m}
    (hF : DifferentiableAt ℝ F (ray v p)) (hT : DifferentiableAt ℝ T p)
    (eq : (fun z => F (ray v z)) =ᶠ[𝓝 p] fun z => z.1^3 • T z)
    (u : Vec m) (x : ℝ) (w : Vec (q+1)) :
    fderiv ℝ F (ray v p) ((u,(p.1*x) • v+p.1^2 • w),0) =
      p.1^3 • fderiv ℝ T p (0,u,0,x,w) := by
  let path (s : ℝ) : ℝ × Param m q :=
    (p.1,(p.2.1+s • u,p.2.2.1,p.2.2.2.1+s*x,p.2.2.2.2+s • w))
  have bu := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add p.2.1
  have bx := ((hasDerivAt_id (0:ℝ)).mul_const x).const_add p.2.2.2.1
  have bw := ((hasDerivAt_id (0:ℝ)).smul_const w).const_add p.2.2.2.2
  have path0 : path 0 = p := by simp [path]
  have hp : HasDerivAt path (0,u,0,x,w) 0 := by
    simpa [path] using (hasDerivAt_const (0:ℝ) p.1).prodMk
      (bu.prodMk ((hasDerivAt_const (0:ℝ) p.2.2.1).prodMk (bx.prodMk bw)))
  have hr : HasDerivAt (fun s => ray v (path s)) ((u,(p.1*x) • v+p.1^2 • w),0) 0 := by
    simpa [path,ray] using
      (bu.prodMk ((((bx.const_mul p.1).smul_const v).add (bw.const_smul (p.1^2))))).prodMk
        (hasDerivAt_const (0:ℝ) (p.1^2*p.2.2.1))
  have lhs := (path0.symm ▸ hF).hasFDerivAt.comp_hasDerivAt 0 hr
  have rhs := ((path0.symm ▸ hT).hasFDerivAt.comp_hasDerivAt 0 hp).const_smul (p.1^3)
  have he := eq.comp_tendsto (path0 ▸ hp.continuousAt.tendsto)
  have val := lhs.unique (rhs.congr_of_eventuallyEq he)
  simpa only [path0] using val

/-- At every nonzero signed radius, the three partial differentials are
controlled by the derivative of the same cubic factor. Both stable and
critical directions are taken in the original, unscaled normal fiber. -/
theorem derivatives_of_factor {v : Vec (q+1)} {p : ℝ × Param m q}
    {F : State m q → Vec m} {T : ℝ × Param m q → Vec m}
    (hn : p.1 ≠ 0) (hF : DifferentiableAt ℝ F (ray v p)) (hT : DifferentiableAt ℝ T p)
    (eq : (fun z => F (ray v z)) =ᶠ[𝓝 p] fun z => z.1^3 • T z) :
    ‖td F (ray v p)‖ ≤ ‖fderiv ℝ T p‖ * |p.1|^3 ∧
    ‖nd F (ray v p) v‖ ≤ ‖fderiv ℝ T p‖ * |p.1|^2 ∧
    ‖nd F (ray v p)‖ ≤ ‖fderiv ℝ T p‖ * |p.1| := by
  let L := fderiv ℝ T p
  have main := factor_direction hF hT eq
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    have e := main u 0 0
    simp only [mul_zero,zero_smul,smul_zero,add_zero] at e
    change ‖fderiv ℝ F (ray v p) ((u,0),0)‖ ≤ _
    rw [e,norm_smul,Real.norm_eq_abs,abs_pow]
    have b := L.le_opNorm (0,u,0,0,0)
    simp [Prod.norm_def] at b
    change |p.1|^3 * ‖L (0,u,0,0,0)‖ ≤ ‖L‖ * |p.1|^3 * ‖u‖
    nlinarith only [mul_le_mul_of_nonneg_left b (show 0≤|p.1|^3 by positivity)]
  constructor
  · have e := main 0 1 0
    simp only [mul_one,smul_zero,add_zero] at e
    have de : p.1 • nd F (ray v p) v = p.1^3 • L (0,0,0,1,0) := by
      rw [← map_smul]
      exact e
    have b := L.le_opNorm (0,0,0,1,0)
    simp [Prod.norm_def] at b
    have bd := congrArg norm de
    simp only [norm_smul,Real.norm_eq_abs,abs_pow] at bd
    apply le_of_mul_le_mul_left (a:=|p.1|) _ (abs_pos.mpr hn)
    change _ ≤ |p.1| * (‖L‖ * |p.1|^2)
    rw [bd]
    nlinarith only [mul_le_mul_of_nonneg_left b (show 0≤|p.1|^3 by positivity)]
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    have e := main 0 0 w
    simp only [mul_zero,zero_smul,zero_add] at e
    have de : p.1^2 • nd F (ray v p) w = p.1^3 • L (0,0,0,0,w) := by
      rw [← map_smul]
      exact e
    have b := L.le_opNorm (0,0,0,0,w)
    simp [Prod.norm_def] at b
    have bd := congrArg norm de
    simp only [norm_smul,Real.norm_eq_abs,abs_pow] at bd
    apply le_of_mul_le_mul_left (a:=|p.1|^2) _ (by positivity)
    change _ ≤ |p.1|^2 * (‖L‖ * |p.1| * ‖w‖)
    rw [bd]
    nlinarith only [mul_le_mul_of_nonneg_left b (show 0≤|p.1|^3 by positivity)]

#print axioms derivatives_of_factor
end EoS.R5.Fermi.Weighted

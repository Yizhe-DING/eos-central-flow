module

public import EoS.R5ParabolicTiltStatement
public import EoS.R5CurvedWitness
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The squared sharpness penalty leaves the entire critical arc unchanged,
but changes the covariant Hessian of the tilt in the unit sharpness direction. -/

public section
noncomputable section

namespace EoS.R5.ParabolicTilt
open Flat Flat.Witness
open scoped ContDiff

private abbrev cp (i : Fin 2) : Vec 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
private theorem dcoord (i : Fin 2) (z : Vec 2) : fderiv ℝ (fun v : Vec 2 => v i) z = cp i :=
  (cp i).hasFDerivAt.fderiv
@[local simp] private theorem cp_val (i : Fin 2) (v : Vec 2) : cp i v = v i := rfl

private theorem gradient_sharp (y : Vec 2) :
    grad curvedS y = vec2 (2*y 0*factor (y 1)) ((1+2*y 1)*(1+(y 0)^2)) := by
  ext i
  change fderiv ℝ curvedS y (EuclideanSpace.single i 1) = _
  have dx : DifferentiableAt ℝ (fun v : Vec 2 => v 0) y := (cp 0).differentiableAt
  have dv : DifferentiableAt ℝ (fun v : Vec 2 => v 1) y := (cp 1).differentiableAt
  unfold curvedS factor
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_mul, fderiv_fun_pow, dcoord,
    add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, cp_val]
  fin_cases i <;> norm_num [vec2, EuclideanSpace.single, PiLp.single_apply] <;> ring

private theorem unchanged {y : Vec 2} (hy : curvedS y=2) :
    sigma y = curvedSigma y ∧ field y = curvedF y := by
  have dx : DifferentiableAt ℝ (fun v : Vec 2 => v 0) y := (cp 0).differentiableAt
  have dv : DifferentiableAt ℝ (fun v : Vec 2 => v 1) y := (cp 1).differentiableAt
  have ds : DifferentiableAt ℝ curvedS y := by unfold curvedS factor; fun_prop
  have dh : DifferentiableAt ℝ (curvedH ∘ embed) y := by
    change DifferentiableAt ℝ (fun v : Vec 2 => -v 0-v 1) y
    fun_prop
  have hg : grad (tilt ∘ embed) y = grad (curvedH ∘ embed) y := by
    have d := ds.hasFDerivAt.sub_const 2
    have dpen := dh.hasFDerivAt.add (((d.mul d).mul_const (1/2 : ℝ)))
    have hd := dpen.congr_of_eventuallyEq (f₁ := tilt ∘ embed)
      (Filter.Eventually.of_forall (fun v => by
        change curvedH (embed v)+(curvedS v-2)^2/2 = _
        simp [pow_two, div_eq_mul_inv]))
    ext i
    change fderiv ℝ (tilt ∘ embed) y _ = fderiv ℝ (curvedH ∘ embed) y _
    rw [hd.fderiv]
    simp [hy]
  have hi : inducedGrad (tilt ∘ embed) y = inducedGrad (curvedH ∘ embed) y := by
    unfold inducedGrad; rw [hg]
  have hσ : sigma y = curvedSigma y := by unfold sigma curvedSigma; rw [hi]
  exact ⟨hσ, by unfold field curvedF; rw [hi, hσ]⟩

private theorem slope_formula (u : ℝ) :
    slope u = Real.sqrt ((1+u^2)*(4*u/(1+u^2))*(4*u/(1+u^2))+(1+u^2)*(1+u^2)) := by
  simp only [slope, inducedInner, inducedGrad, gradient_sharp]
  simp [vec2, factor]
  congr 1
  ring

private theorem slope_zero : slope 0=1 := by rw [slope_formula]; norm_num

private theorem transport : deriv (fun u => Real.log (slope u)) 0 = 0 := by
  have he (u : ℝ) : slope (-u) = slope u := by
    rw [slope_formula, slope_formula]; congr 1; ring
  have f : (fun x : ℝ => Real.log (slope (-x))) = (fun x : ℝ => Real.log (slope x)) :=
    funext (fun x => congrArg Real.log (he x))
  have hr := deriv_comp_neg (fun x : ℝ => Real.log (slope x)) 0
  rw [f, neg_zero] at hr
  linarith

private theorem sharp_second : (deriv^[2] (fun v => curvedS (vec2 0 v))) 0 = 2 := by
  have hs : (fun v => curvedS (vec2 0 v)) = fun v : ℝ => 2+v+v^2 := by
    funext v; simp [curvedS, factor, vec2]
  have d : deriv (fun v : ℝ => 2+v+v^2) = fun v => 1+2*v := by
    funext v
    simp (disch := fun_prop) [deriv_fun_add]
  rw [hs]
  change deriv (deriv (fun v : ℝ => 2+v+v^2)) 0 = 2
  rw [d]
  simp

private theorem tilt_second : (deriv^[2] (fun v => tilt (embed (vec2 0 v)))) 0 = 1 := by
  have hh : (fun v => tilt (embed (vec2 0 v))) =
      fun v : ℝ => -v + (v+v^2)^2/2 := by
    funext v
    simp [tilt, curvedH, embed, factor, vec2, vec3]
    ring
  have d : deriv (fun v : ℝ => -v + (v+v^2)^2/2) = fun v => -1+v+3*v^2+2*v^3 := by
    funext v
    simp (disch := fun_prop) [deriv_fun_add]
    ring
  rw [hh]
  change deriv (deriv (fun v : ℝ => -v + (v+v^2)^2/2)) 0 = 1
  rw [d]
  simp (disch := fun_prop) [deriv_fun_add]

private theorem normal_jets :
    (deriv^[4] (fun x => curvedG (vec3 0 0 x))) 0 = 0 ∧
    (deriv^[3] (fun x => curvedG (vec3 0 0 x))) 0 = 0 := by
  have hg : (fun x => curvedG (vec3 0 0 x)) = fun x : ℝ => x^2 := by
    funext x; simp [curvedG, vec3, factor]
  rw [hg]
  have d : deriv (fun x : ℝ => x^2) = fun x => 2*x := by funext x; simp
  have dd : deriv (fun x : ℝ => 2*x) = fun _ => 2 := by funext x; simp
  change deriv (deriv (deriv (deriv (fun x : ℝ => x^2)))) 0 = _ ∧ deriv (deriv (deriv (fun x : ℝ => x^2))) 0 = _
  rw [d,dd]
  simp

theorem parabolic_tilt_witness : WitnessStatement := by
  obtain ⟨_,_,hs,gs,cs,cf,T,Y,hT,hY,arc⟩ := curved_witness
  obtain ⟨hz, hf⟩ := unchanged hs
  refine ⟨?_,?_,gs,hf.trans cf,hz.trans cs,?_,T,Y,hT,hY,?_⟩
  · intro u
    have hc : Continuous (fun z : ℝ => Real.sqrt (1+z^2)) := by fun_prop
    have ha : HasDerivAt arclength (Real.sqrt (1+u^2)) u := (hc.integral_hasStrictDerivAt 0 u).hasDerivAt
    refine ⟨ha,fun a b => ?_⟩
    rw [ha.deriv, mul_pow, Real.sq_sqrt (by positivity)]
  · intro v
    ext i
    fin_cases i <;> norm_num [embed, vec2, vec3]
  · dsimp only [rate]
    rw [hz, cs, slope_zero, sharp_second, tilt_second, normal_jets.1, normal_jets.2, transport]
    norm_num
  · intro t ht
    obtain ⟨hcrit,hpos,hd⟩ := arc t ht
    obtain ⟨hσ, hfield⟩ := unchanged hcrit
    exact ⟨hcrit, hσ.symm ▸ hpos, hfield.symm ▸ hd⟩

example : type_of% parabolic_tilt_witness = WitnessStatement := rfl
#print axioms parabolic_tilt_witness

end EoS.R5.ParabolicTilt

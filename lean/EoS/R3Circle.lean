module

public import EoS.R3CircleStatement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open Set Filter Topology MeasureTheory
open scoped ContDiff Interval

theorem cylinder_open : IsOpen positiveCylinder := isOpen_lt continuous_const continuous_fst

theorem rotate_add (s t : ℝ) (p : CircleState) :
    rotate s (rotate t p) = rotate (s+t) p := by
  dsimp [rotate]; rw [Real.cos_add,Real.sin_add]
  congr 1; congr 1 <;> ring

theorem rotate_period (p : CircleState) : rotate (2*Real.pi) p = p := by
  simp [rotate]

private theorem scaled_window (f : ℝ → ℝ) (hf : Continuous f) (T t : ℝ) :
    (∫ s in (0:ℝ)..T, s*f (s+t)) =
      (∫ y in (0:ℝ)..T+t, y*f y) - (∫ y in (0:ℝ)..t, y*f y) -
      t*((∫ y in (0:ℝ)..T+t, f y)-(∫ y in (0:ℝ)..t, f y)) := by
  have hc : Continuous (fun y => y*f y) := continuous_id.mul hf
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (f:=fun y => y*f y) (g:=fun y => t*f y) (hc.intervalIntegrable _ _) ((continuous_const.mul hf).intervalIntegrable _ _)]
  have shift := intervalIntegral.integral_comp_add_right (a:=0) (b:=T)
    (fun y => y*f y-t*f y) t
  rw [zero_add] at shift
  rw [← shift]
  apply intervalIntegral.integral_congr
  intro s _; ring

private theorem int_deriv (f : ℝ → ℝ) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun z => ∫ y in (0:ℝ)..z, f y) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem circle_primitive_smooth : CircleStatement := by
  intro f hf
  let T := 2*Real.pi
  let it (p : CircleState) (t : ℝ) := t*f (rotate t p)
  have hc : ContDiffOn ℝ ∞ it.uncurry (positiveCylinder ×ˢ [[0,T]]) := by
    have rot : ContDiff ℝ ∞ (fun w : CircleState × ℝ => rotate w.2 w.1) := by
      unfold rotate; fun_prop
    exact contDiff_snd.contDiffOn.mul (hf.comp rot.contDiffOn (fun _ hw => hw.1))
  have hs : ContDiffOn ℝ ∞ (circlePrimitive f) positiveCylinder :=
    (ContDiffOn.parametric_intervalIntegral (μ:=volume) cylinder_open hc).div_const _
  refine ⟨hs,?_⟩
  intro p hp
  let q (s : ℝ) := f (rotate s p)
  have hq : Continuous q := by
    have h : Continuous (fun s => rotate s p) := by unfold rotate; fun_prop
    exact hf.continuousOn.comp_continuous h (fun _ => hp)
  let g (s : ℝ) := s*q s
  have hg : Continuous g := continuous_id.mul hq
  let J (s : ℝ) := ∫ y in (0:ℝ)..s, q y
  let G (s : ℝ) := ∫ y in (0:ℝ)..s, g y
  have hJ (z : ℝ) : HasDerivAt J (q z) z := int_deriv _ hq z
  have hG (z : ℝ) : HasDerivAt G (g z) z := int_deriv _ hg z
  have hshift : HasDerivAt (fun t : ℝ => T+t) 1 0 :=
    (hasDerivAt_id (0:ℝ)).const_add T
  have hdG : HasDerivAt (fun t => G (T+t)) (g T) 0 := by
    simpa! [Function.comp_def] using (hG (T+0)).comp 0 hshift
  have hdJ : HasDerivAt (fun t => J (T+t)) (q T) 0 := by
    simpa! [Function.comp_def] using (hJ (T+0)).comp 0 hshift
  have hd := (((hdG.sub (hG 0)).sub ((hasDerivAt_id (0:ℝ)).mul (hdJ.sub (hJ 0)))).div_const T)
  have eq (t : ℝ) : circlePrimitive f (rotate t p) =
      (G (T+t)-G t-t*(J (T+t)-J t))/T := by
    unfold circlePrimitive
    change (∫ s in (0:ℝ)..T, s*f (rotate s (rotate t p)))/T = _
    simp_rw [rotate_add]
    exact congrArg (· /T) (scaled_window q hq T t)
  simp_rw [eq]
  have coeff : (g T - g 0 -(1*(J (T+0)-J 0)+0*(q T-q 0)))/T =
      f p-circleMean f p := by
    simp [g,q,T,J,circleMean,rotate_period]
    field_simp [Real.pi_ne_zero]
  change HasDerivAt (fun t => (G (T+t)-G t-t*(J (T+t)-J t))/T)
    ((g T - g 0 -(1*(J (T+0)-J 0)+0*(q T-q 0)))/T) 0 at hd
  rwa [coeff] at hd

/-- Fréchet derivative in the angular direction, ready to multiply by a
    variable angular velocity after the smooth change of potential coordinate. -/
theorem circle_generator {f : CircleState → ℝ} (hf : ContDiffOn ℝ ∞ f positiveCylinder)
    {p : CircleState} (hp : p ∈ positiveCylinder) :
    fderiv ℝ (circlePrimitive f) p (0,p.2.2,-p.2.1) = f p-circleMean f p := by
  have h := circle_primitive_smooth f hf
  have hd := (h.1.contDiffAt (cylinder_open.mem_nhds hp)).differentiableAt (by simp)
  have rot : HasDerivAt (fun s => rotate s p) (0,p.2.2,-p.2.1) 0 := by
    unfold rotate
    have hc := Real.hasDerivAt_cos 0
    have hs := Real.hasDerivAt_sin 0
    exact (hasDerivAt_const _ _).prodMk (by
      convert (((hc.const_mul p.2.1).add (hs.const_mul p.2.2)).prodMk
        ((hs.const_mul (-p.2.1)).add (hc.const_mul p.2.2))) using 1; simp)
  have rz : rotate 0 p = p := by simp [rotate]
  have atrot : DifferentiableAt ℝ (circlePrimitive f) (rotate 0 p) := rz.symm ▸ hd
  have hh := atrot.hasFDerivAt.comp_hasDerivAt 0 rot
  change HasDerivAt (fun θ => circlePrimitive f (rotate θ p)) _ 0 at hh
  simpa [rz] using hh.unique (h.2 p hp)

theorem circleMean_smooth {f : CircleState → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (circleMean f) := by
  let G (p : CircleState × ℝ) := f (rotate p.2 p.1)
  have hc : ContDiff ℝ ∞ G := by dsimp [G,rotate]; fun_prop
  exact hc.parametric_intervalIntegral.div_const _

theorem circleMean_rotate (f : CircleState → ℝ) (s : ℝ) (p : CircleState) :
    circleMean f (rotate s p) = circleMean f p := by
  let q (t : ℝ) := f (rotate t p)
  let T := 2*Real.pi
  have hp : Function.Periodic q T := by
    intro t; simp only [q,← rotate_add, T,rotate_period]
  unfold circleMean; simp_rw [rotate_add]
  change (∫ t in (0:ℝ)..T, q (t+s))/T = (∫ t in (0:ℝ)..T, q t)/T
  rw [intervalIntegral.integral_comp_add_right,zero_add,show T+s=s+T by ring,
    hp.intervalIntegral_add_eq s 0,zero_add]

theorem circle_instance : ContDiffOn ℝ ∞ (fun p : CircleState => p.2.1) positiveCylinder :=
  (contDiff_fst.comp contDiff_snd).contDiffOn

#print axioms circle_primitive_smooth
#print axioms circle_generator
end EoS.R3.Action

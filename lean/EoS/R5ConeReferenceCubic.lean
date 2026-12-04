module
public import EoS.R5ConeMetricDerivatives
public import EoS.R5ConeSharpStep
public import EoS.R5FlatDivision

/- Goal: factor the genuine metric reference tangent defect at signed
amplitudes. Progress: a smooth cubic coefficient over the full parameter
space, also at changing critical lines. Next: cancel it along real steps. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone
open Flat (Vec Pt)
open Set Filter Flat.Division
open scoped ContDiff Topology
variable {m q : ℕ}

private theorem divide_order {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {f : ℝ × P → Z}
    {U : Set P} (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U)) {p : P} (hp : p∈U)
    {C μ : ℝ} (hμ : 0<μ) (n : ℕ)
    (bound : ∀ t : ℝ, 0<t → t≤μ → ‖f (t,p)‖ ≤ C*t^(n+1)) :
    (∀ t : ℝ, f (t,p)=t • quotient f (t,p)) ∧
    ∀ t : ℝ, 0<t → t≤μ → ‖quotient f (t,p)‖ ≤ C*t^n := by
  have smooth := (hf (0,p) ⟨mem_univ _,hp⟩).contDiffAt ((isOpen_univ.prod hu).mem_nhds ⟨mem_univ _,hp⟩)
  have cont : ContinuousAt (fun t : ℝ => f (t,p)) 0 := smooth.continuousAt.comp (f:=fun t : ℝ => (t,p))
    (continuousAt_id.prodMk continuousAt_const)
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖f (t,p)‖ ≤ C*t^(n+1) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hμ)] with t ht htμ
    exact bound t ht (le_of_lt htμ)
  have z := le_of_tendsto_of_tendsto
    (cont.norm.tendsto.mono_left nhdsWithin_le_nhds)
    (((continuous_const.mul (continuous_id.pow (n+1))).continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds) ev
  have zero : f (0,p) = 0 := norm_le_zero_iff.mp (by simpa using z)
  have fact (t : ℝ) : f (t,p)=t • quotient f (t,p) := by
    simpa [zero] using factor_on (isOpen_univ.prod hu) hf t p (fun _ _ => ⟨mem_univ _,hp⟩)
  refine ⟨fact,?_⟩
  intro t ht hb
  have est := bound t ht hb
  rw [fact,norm_smul,Real.norm_eq_abs,abs_of_pos ht,pow_succ] at est
  exact le_of_mul_le_mul_left (a:=t) (by nlinarith only [est]) ht

abbrev TangentParameters (m q : ℕ) := Vec m × Vec (q+1) × Vec (q+1)

/-- The leading tangent drift is subtracted at the current footpoint.
The first vector parameter is projected so the lift depends smoothly
on an arbitrary supplied direction, including zero. -/
def tangentDefect (D : Cone.Data m q) (z : ℝ × TangentParameters m q) :=
  let t := z.1
  let y := z.2.1
  let u := Flat.Spectrum.topProjector D.flat y z.2.2.1
  let ξ := t • u+t^2 • z.2.2.2
  ((Robust.step (reference D) (t^2) (y,ξ)).1-y) +
    t^2 • (Robust.metricGrad D.metric (Flat.hV D.flat) y +
      (inner ℝ u u/2) • Robust.metricGrad D.metric D.flat.s y)

private theorem tangent_defect_smooth (D : Cone.Data m q) :
    ContDiffOn ℝ ∞ (tangentDefect D) (univ ×ˢ {p : TangentParameters m q | p.1 ∈ D.flat.openSet}) := by
  intro z hz
  let t (p : ℝ × TangentParameters m q) := p.1
  let y (p : ℝ × TangentParameters m q) := p.2.1
  let v (p : ℝ × TangentParameters m q) := Flat.Spectrum.topProjector D.flat (y p) p.2.2.1
  let ξ (p : ℝ × TangentParameters m q) := t p • v p+(t p)^2 • p.2.2.2
  have hy : y z ∈ D.flat.openSet := hz.2
  have yt : ContDiffAt ℝ ∞ y z := contDiffAt_snd.fst
  have vt : ContDiffAt ℝ ∞ v z := (((Flat.Spectrum.topProjector_smooth D.flat).contDiffAt
    (D.flat.isOpen.mem_nhds hy)).comp z yt).clm_apply contDiffAt_snd.snd.fst
  have xt : ContDiffAt ℝ ∞ ξ z := (contDiffAt_fst.smul vt).add ((contDiffAt_fst.pow 2).smul contDiffAt_snd.snd.snd)
  let g (p : ℝ × Pt m q) (a : Vec m) := Flat.loss D.flat p.1 (a,p.2.2)
  have f : ContDiff ℝ ∞ (fun z : (ℝ × Pt m q) × Vec m => (z.2,z.1.2.2)) :=
    contDiff_snd.prodMk contDiff_fst.snd.snd
  have sm : ContDiff ℝ ∞ (Function.uncurry g) :=
    (D.flat.smoothG.comp f).add (contDiff_fst.fst.mul (D.flat.smoothH.comp f))
  have grad := ContDiff.fderiv (m:=∞) (n:=∞) (f:=g) (g:=fun p => p.2.1) sm contDiff_snd.fst (by simp)
  let I := (InnerProductSpace.toDual ℝ (Vec m)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hg : ContDiffAt ℝ ∞ (fun a => (D.metric.gram a).symm.toContinuousLinearMap) (y z) := by
    rw [show (fun a => (D.metric.gram a).symm.toContinuousLinearMap) =
      fun a => (D.metric.gram a).toContinuousLinearMap.inverse from funext (fun a => (ContinuousLinearMap.inverse_equiv _).symm)]
    exact ((ContinuousLinearMap.isInvertible_equiv (f:=D.metric.gram (y z))).contDiffAt_map_inverse
      (𝕜:=ℝ) (n:=∞)).comp (y z) (D.metric.smooth.contDiffAt (D.flat.isOpen.mem_nhds hy))
  have impulse := (hg.comp z yt).clm_apply (((I.contDiff.comp grad).contDiffAt).comp z
    ((contDiffAt_fst.pow 2).prodMk (yt.prodMk xt)))
  have st := (ConeMetric.smooth_grad D.metric D.flat.isOpen hy
    (D.flat.smoothS.contDiffAt (D.flat.isOpen.mem_nhds hy))).comp z yt
  have hv : ContDiff ℝ ∞ (Flat.hV D.flat) := D.flat.smoothH.comp (contDiff_id.prodMk contDiff_const)
  have ht := (ConeMetric.smooth_grad D.metric D.flat.isOpen hy hv.contDiffAt).comp z yt
  have total := impulse.neg.add ((contDiffAt_fst.pow 2).smul (ht.add (((vt.inner ℝ vt).div_const 2).smul st)))
  apply (total.congr_of_eventuallyEq _).contDiffWithinAt
  apply Eventually.of_forall
  intro p
  simp [tangentDefect,Robust.step,reference,Robust.metricGrad,Flat.grad_riesz,I,g,y,t,ξ,v,Function.comp_def]

/-- The same smooth coefficient works at positive and negative signed
steps for every metric reference update in the spectral domain. -/
theorem reference_cubic_factor (D : Cone.Data m q) :
    ∃ Q : ℝ × TangentParameters m q → Vec m,
      ContDiffOn ℝ ∞ Q (univ ×ˢ {p : TangentParameters m q | p.1∈D.flat.openSet}) ∧
      ∀ t y u w, y ∈ D.flat.openSet →
      tangentDefect D (t,y,u,w) = t^3 • Q (t,y,u,w) := by
  let U := {p : TangentParameters m q | p.1∈D.flat.openSet}
  have op : IsOpen U := D.flat.isOpen.preimage continuous_fst
  let F := tangentDefect D
  have sm : ContDiffOn ℝ ∞ F (univ ×ˢ U) := tangent_defect_smooth D
  have qs {G : ℝ × TangentParameters m q → Vec m} (h : ContDiffOn ℝ ∞ G (univ ×ˢ U)) :=
    quotient_smoothOn (isOpen_univ.prod op) h (fun p hp _ _ => ⟨mem_univ _,hp.2⟩)
  refine ⟨quotient (quotient (quotient F)),qs (qs (qs sm)),?_⟩
  intro t y u w hy
  let p : TangentParameters m q := (y,u,w)
  let a := inner ℝ (D.flat.v y) u
  let B := max |a| ‖w‖
  have hB : 0 ≤ B := (abs_nonneg _).trans (le_max_left ..)
  obtain ⟨C,μ,hC,hμ,law⟩ := Robust.tangent_step (reference D) (isCompact_singleton (x:=y))
    (singleton_subset_iff.mpr hy) hB
  have per (s : ℝ) (sp : 0<s) (ss : s≤μ) : ‖F (s,p)‖ ≤ C*s^3 := by
    have e := law s y a w sp.le ss (mem_singleton y) (le_max_left ..) (le_max_right ..)
    have unit : inner ℝ (D.flat.v y) (D.flat.v y) = 1 := by rw [real_inner_self_eq_norm_sq,D.flat.unit y hy]; norm_num
    simpa only [F,tangentDefect,p,Flat.Spectrum.topProjector_apply,real_inner_smul_left,real_inner_smul_right,
      unit,mul_one,← pow_two,a,reference] using e
  have pp : p ∈ U := hy
  obtain ⟨e0,b0⟩ := divide_order op sm pp hμ 2 per
  obtain ⟨e1,b1⟩ := divide_order op (qs sm) pp hμ 1 b0
  obtain ⟨e2,_⟩ := divide_order op (qs (qs sm)) pp hμ 0 b1
  change F (t,p) = _
  rw [e0,e1,e2,smul_smul,smul_smul]
  congr 1; ring

#print axioms reference_cubic_factor
end EoS.R5.Cone

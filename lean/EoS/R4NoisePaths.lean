module

public import EoS.R4NoiseAction
import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section
namespace EoS.R4.NoisyAction
open EoS.R3.Action EoS.R4.Action Set MeasureTheory Filter Topology
open scoped ENNReal unitInterval

abbrev Stream := ℕ → ℝ

def prepend (sgn : ℝ) (w : I × Stream) : Stream
  | 0 => sgn*(w.1:ℝ)
  | j+1 => w.2 j

private theorem prepend_meas (sgn : ℝ) : Measurable (prepend sgn) := by
  apply Measurable.of_eval
  intro j
  cases j with
  | zero => exact measurable_const.mul (measurable_subtypeVal.comp measurable_fst)
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

/-- Law of the first n innovations with unused stream entries set to zero.
Each step takes a product with a new independent uniform magnitude and
mixes the two signs with equal probability. -/
def streamLaw : ℕ → Measure Stream
  | 0 => Measure.dirac (fun _ => 0)
  | n+1 =>
    let μ := (volume (α:=I)).prod (streamLaw n)
    (2:ℝ≥0∞)⁻¹ • (μ.map (prepend 1)+μ.map (prepend (-1)))

instance streamLaw_probability (n : ℕ) : IsProbabilityMeasure (streamLaw n) := by
  induction n with
  | zero => change IsProbabilityMeasure (Measure.dirac _); infer_instance
  | succ n ih =>
    let _ := ih
    constructor
    simp [streamLaw,Measure.map_apply (prepend_meas _) MeasurableSet.univ]
    exact ENNReal.inv_two_add_inv_two

/-- Forward path up to j by consuming exactly j innovations. -/
def sampled (t τ : ℝ) : ℕ → X → Stream → X
  | 0,p,_ => p
  | j+1,p,ω => sampled t τ j (update t (τ*ω 0) p) (fun i => ω (i+1))

private theorem sampled_meas (t τ : ℝ) (j : ℕ) :
    Measurable (fun w : X × Stream => sampled t τ j w.1 w.2) := by
  induction j with
  | zero => exact measurable_fst
  | succ j ih =>
    apply ih.comp (f:=fun w : X × Stream => (update t (τ*w.2 0) w.1,fun i => w.2 (i+1)))
    apply Measurable.prodMk
    · unfold update scaled; fun_prop
    · apply Measurable.of_eval
      intro i
      exact (measurable_pi_apply (i+1)).comp measurable_snd

private theorem area_meas : Measurable oscArea := by
  have sm : Continuous (phaseArea ∘ fun p : X => (1,p)) :=
    physical_differentials.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun p => by change (0:ℝ)<1; norm_num)
  exact sm.measurable.comp ((Real.measurable_log.comp measurable_fst).prodMk measurable_snd)

def missed (target η : ℝ) : Set X := {p | p.1=0 ∨ η≤|oscArea p-target|}

private theorem missed_meas (target η : ℝ) : MeasurableSet (missed target η) :=
  (measurableSet_eq_fun measurable_fst measurable_const).union
    (measurableSet_le measurable_const (continuous_abs.measurable.comp (area_meas.sub measurable_const)))

def exits (t τ target η : ℝ) (n : ℕ) (p : X) : Set Stream :=
  {ω | ∃ j ≤ n, sampled t τ j p ω ∈ missed target η}

private theorem exits_meas (t τ target η : ℝ) (n : ℕ) (p : X) :
    MeasurableSet (exits t τ target η n p) := by
  unfold exits
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion (fun j => ?_)
  by_cases hj : j≤n
  · simp only [hj,true_and]
    have hm : Measurable (fun ω : Stream => sampled t τ j p ω) :=
      (sampled_meas t τ j).comp ((measurable_const (a:=p)).prodMk measurable_id)
    exact hm (missed_meas target η)
  · simp [hj]

private theorem risk_meas (t τ target η : ℝ) (n : ℕ) : Measurable (risk t τ target η n) := by
  classical
  induction n with
  | zero =>
    simp only [risk]
    exact Measurable.ite (missed_meas target η) measurable_const measurable_const
  | succ j ih =>
    simp only [risk]
    apply Measurable.ite (missed_meas target η) measurable_const
    apply Measurable.lintegral_prod_right
    apply Measurable.div_const
    apply Measurable.add <;> apply ih.comp <;> unfold update scaled <;> fun_prop

private theorem shift_exit {t τ target η : ℝ} {n : ℕ} {p : X} (good : p ∉ missed target η)
    (s : ℝ) (v : I) :
    Prod.mk v ⁻¹' (prepend s ⁻¹' exits t τ target η (n+1) p) =
      exits t τ target η n (update t (τ*(s*(v:ℝ))) p) := by
  ext ω
  constructor
  · rintro ⟨j,hj,b⟩
    cases j with
    | zero => exact (good b).elim
    | succ i => exact ⟨i,by omega,b⟩
  · rintro ⟨i,hi,b⟩
    exact ⟨i+1,by omega,b⟩

/-- The backward risk used in the quantitative estimate equals the measure
of a pathwise exit on the independent finite innovation product. -/
theorem risk_is_exit_probability (t τ target η : ℝ) (n : ℕ) (p : X) :
    streamLaw n (exits t τ target η n p)=risk t τ target η n p := by
  induction n generalizing p with
  | zero =>
    by_cases h : p∈missed target η
    · have eq : exits t τ target η 0 p=univ := eq_univ_of_forall (fun _ => ⟨0,le_refl _,h⟩)
      change p.1=0 ∨ η≤|oscArea p-target| at h
      simp only [eq,measure_univ,risk,h,↓reduceIte]
    · have eq : exits t τ target η 0 p=∅ := by
        ext ω; simp [exits,sampled,h]
      change ¬(p.1=0 ∨ η≤|oscArea p-target|) at h
      simp only [eq,measure_empty,risk,h,↓reduceIte]
  | succ n ih =>
    by_cases h : p ∈ missed target η
    · have eq : exits t τ target η (n+1) p=univ :=
        eq_univ_of_forall (fun _ => ⟨0,Nat.zero_le _,h⟩)
      change p.1=0 ∨ η≤|oscArea p-target| at h
      simp only [eq,measure_univ,risk,h,↓reduceIte]
    have hn : ¬(p.1=0 ∨ η≤|oscArea p-target|) := h
    rw [risk,ite_eq_right_iff.mpr (fun bad => (hn bad).elim)]
    let B := exits t τ target η (n+1) p
    have mB : MeasurableSet B := exits_meas _ _ _ _ _ _
    have integral (s : ℝ) : ((volume (α:=I)).prod (streamLaw n)).map (prepend s) B =
        ∫⁻ v : I, risk t τ target η n (update t (τ*(s*(v:ℝ))) p) := by
      rw [Measure.map_apply (prepend_meas _) mB, Measure.prod_apply ((prepend_meas _) mB)]
      exact lintegral_congr (fun v => by rw [shift_exit h,ih])
    change (streamLaw (n+1)) B = _
    rw [streamLaw]
    rw [smul_apply,add_apply,integral,integral]
    have mplus : Measurable (fun v : I => risk t τ target η n (update t (τ*(v:ℝ)) p)) := by
      apply (risk_meas _ _ _ _ _).comp
      unfold update scaled; fun_prop
    simp only [one_mul,neg_one_mul,mul_neg,smul_eq_mul]
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (by norm_num),lintegral_add_left mplus]
    rw [mul_comm]

/-- The iterate in the original x and r coordinates. -/
def rawSampled (ε ν : ℝ) : ℕ → X → Stream → X
  | 0,p,_ => p
  | j+1,p,ω =>
    let q := gd 2 0 0 0 ε p
    rawSampled ε ν j (q.1+ν*ω 0,q.2) (fun i => ω (i+1))

theorem raw_path_coupling (t τ : ℝ) (j : ℕ) (p : X) (ω : Stream) :
    rawSampled (t^2) (t*τ) j (t*p.1,t*p.2) ω =
      (t*(sampled t τ j p ω).1,t*(sampled t τ j p ω).2) := by
  induction j generalizing p ω with
  | zero => rfl
  | succ j ih =>
    simp only [rawSampled,sampled,mul_assoc]
    rw [raw_noise_step,ih]

/-- Uniform-in-time convergence in probability for every vanishing noise
ratio, with seed and sample horizon allowed to vary across the grids. -/
theorem sublinear_noise_preserves_action {T M η : ℝ} (hT : 0≤T) (hM : 0≤M) (hη : 0<η)
    {ε ν E a : ℕ → ℝ} {k : ℕ → ℕ} (he : ∀ n, 0<ε n) (hn : ∀ n, 0≤ν n)
    (ez : Tendsto ε atTop (𝓝 0)) (ratio : Tendsto (fun n => ν n/ε n) atTop (𝓝 0))
    (seeds : ∀ n, 0≤E n ∧ E n≤M ∧ |a n|=Real.exp (-E n))
    (horizon : ∀ n, (k n:ℝ)*ε n≤T) :
    Tendsto (fun n => streamLaw (k n) (exits (Real.sqrt (ε n)) (ν n/Real.sqrt (ε n))
      (oscArea (a n,0)) η (k n) (a n,0))) atTop (𝓝 0) := by
  obtain ⟨C,μ,_,hm,law⟩ := weak_action_law T M η hT hM hη
  have realBound : Tendsto (fun n => C*(Real.sqrt (ε n)+(ν n/ε n)^2)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.continuousAt.tendsto.comp ez).add (ratio.pow 2)).const_mul C
  have upper := ENNReal.tendsto_ofReal realBound
  rw [ENNReal.ofReal_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact .of_forall fun _ => bot_le
  · filter_upwards [ez.eventually (gt_mem_nhds hm),ratio.eventually (gt_mem_nhds zero_lt_one)] with n en rn
    rw [risk_is_exit_probability]
    have small : ν n ≤ ε n := by linarith only [(div_lt_iff₀ (he n)).mp rn]
    exact law _ _ _ _ (he n) en.le (hn n) small (seeds n).1 (seeds n).2.1 (seeds n).2.2 _ (horizon n)

#print axioms raw_path_coupling
#print axioms sublinear_noise_preserves_action
#print axioms risk_is_exit_probability
end EoS.R4.NoisyAction

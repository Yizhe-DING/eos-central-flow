module

public import EoS.R4GaussianRisk
public import EoS.R4ScaledCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss
open MeasureTheory EoS.R3.Action Set

/-- Borel measurability on all inputs, including points beyond the good well.
Only the stopped portion of a trajectory needs a positive confining well. -/
theorem area_measurable : Measurable (fun v : Phase => area v.1 v.2.1 v.2.2) := by
  let f (v : Phase) (l : ℝ) := Real.sqrt (2*(v.2.2-V v.1 v.2.1 l))
  have cf : Continuous f.uncurry := by unfold f Function.uncurry V; fun_prop
  let G (p : Phase × ℝ) := ∫ l in (0:ℝ)..p.2, f p.1 l
  have cg : Continuous G := intervalIntegral.continuous_parametric_primitive_of_continuous cf
  let c (v : Phase) := R3.Action.center v.1 v.2.1
  let R (v : Phase) := radius (v.2.2/v.1+c v)
  have cm : Measurable c := by unfold c R3.Action.center; fun_prop
  have rm : Measurable R := by unfold R radius; fun_prop
  have repr (v : Phase) : area v.1 v.2.1 v.2.2=(G (v,c v+R v)-G (v,c v-R v))/Real.pi := by
    have hc : Continuous (f v) := by unfold f V; fun_prop
    have add := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ:=volume) (0:ℝ) (c v-R v)) (hc.intervalIntegrable (c v-R v) (c v+R v))
    change (∫ l in c v-R v..c v+R v, f v l)/_ = _
    dsimp only [G]; congr 1; linarith only [add]
  simp_rw [repr]
  exact ((cg.measurable.comp (measurable_id.prodMk (cm.add rm))).sub
    (cg.measurable.comp (measurable_id.prodMk (cm.sub rm)))).div_const _

private theorem physical_measurable (D : Data) (δ : ℝ) :
    Measurable (fun p : Phase => physical D (δ^2) (unpack δ p)) := by
  have sa := (slope_smooth D).continuous.measurable
  have nh := (normalH_smooth D).continuous.measurable
  have ss := D.smoothS.continuous.measurable
  let b (p : Phase) := -slope D p.1*normalH D p.1
  let d (p : Phase) := (slope D p.1)^2
  let l (p : Phase) := Real.log (|δ*p.2.1|/Real.sqrt (δ^2))
  let u (p : Phase) := (D.s (δ*p.2.2,p.1)-2)/Real.sqrt (δ^2)
  have mb : Measurable b := (sa.comp measurable_fst).neg.mul (nh.comp measurable_fst)
  have md : Measurable d := (sa.comp measurable_fst).pow_const _
  have ml : Measurable l := by
    have x : Measurable (fun p : Phase => δ*p.2.1) :=
      measurable_const.mul (measurable_fst.comp measurable_snd)
    exact Real.measurable_log.comp ((continuous_abs.measurable.comp x).div_const _)
  have mu : Measurable u := ((ss.comp ((measurable_const.mul
    (measurable_snd.comp measurable_snd)).prodMk measurable_fst)).sub_const _).div_const _
  have mV : Measurable (fun p => V (b p) (d p) (l p)) :=
    (mb.neg.mul ml).add ((md.mul (Real.measurable_exp.comp (measurable_const.mul ml))).div_const 4)
  let A (p : Phase) : Phase := (b p,d p,u p^2/2+V (b p) (d p) (l p))
  have ma : Measurable A := mb.prodMk (md.prodMk (((mu.pow_const 2).div_const 2).add mV))
  change Measurable ((fun v : Phase => area v.1 v.2.1 v.2.2) ∘ A)
  exact area_measurable.comp ma

private def jump (D : Data) (δ ν : ℝ) (w : Phase × Stream) : Phase :=
  let q := scaledStep D δ w.1
  (q.1,q.2.1+ν*w.2 0/δ,q.2.2)

private theorem jump_meas (D : Data) (δ ν : ℝ) : Measurable (jump D δ ν) := by
  have s : Continuous (fun w : Phase × Stream => scaledStep D δ w.1) :=
    (scaled_smooth D).continuous.comp (continuous_const.prodMk continuous_fst)
  unfold jump; fun_prop

private def states (D : Data) (δ ν : ℝ) : ℕ → Phase × Stream → Phase
  | 0,w => w.1
  | n+1,w => states D δ ν n (jump D δ ν w,fun i => w.2 (i+1))

private theorem states_meas (D : Data) (δ ν : ℝ) (n : ℕ) : Measurable (states D δ ν n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    apply ih.comp ((jump_meas D δ ν).prodMk _)
    apply Measurable.of_eval; intro i; exact (measurable_pi_apply (i+1)).comp measurable_snd

private theorem states_eq (D : Data) {δ : ℝ} (hd : 0<δ) (ν : ℝ) (j : ℕ) (p : Phase) (w : Stream) :
    raw D (δ^2) ν j (unpack δ p) w=unpack δ (states D δ ν j (p,w)) := by
  induction j generalizing p w with
  | zero => rfl
  | succ j ih =>
    rw [raw,gd_unpack]
    have eqn : kick (unpack δ (scaledStep D δ p)) (ν*w 0)=unpack δ (jump D δ ν (p,w)) := by
      unfold kick jump unpack; dsimp; congr 1; field_simp
    rw [eqn]; exact ih _ _

theorem measurable_shiftedExit (D : Data) (δ ν : ℝ) (Y : ℝ → ℝ) (E η : ℝ)
    (i n : ℕ) (p : Point) (hd : 0<δ) : MeasurableSet (shiftedExit D δ ν Y E η i n p) := by
  have idp : unpack δ (pack δ p)=p := by
    obtain ⟨x,r,z⟩ := p; simp [unpack,pack]; constructor <;> field_simp
  have hs (j : ℕ) : Measurable (fun w : Stream => states D δ ν j (pack δ p,w)) :=
    (states_meas D δ ν j).comp (measurable_const.prodMk measurable_id)
  have hz (t : ℝ) : Measurable (fun v : Phase => deviation D (δ^2) Y E t (unpack δ v)) := by
    have ph := physical_measurable D δ
    unfold deviation obs unpack at *
    fun_prop
  unfold shiftedExit
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion; intro j
  by_cases hj : j≤n
  · simp only [hj,true_and]
    have eqn (w : Stream) : raw D (δ^2) ν j p w=unpack δ (states D δ ν j (pack δ p,w)) := by
      conv_lhs => rw [←idp]
      exact states_eq D hd ν j (pack δ p) w
    simp_rw [eqn]
    rw [Set.ofPred_or]
    apply MeasurableSet.union
    · apply measurableSet_eq_fun _ measurable_const
      exact measurable_const.mul (measurable_fst.comp (measurable_snd.comp (hs j)))
    · exact measurableSet_le measurable_const ((hz _).comp (hs j))
  · simp [hj]

end EoS.R4.Gauss

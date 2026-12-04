module
public import EoS.R5FermiCoreTransfer

/-! R5-04. Target: compensate for discrete clock offsets at the fixed
breakpoints of a compact arc. Progress: control the integrated gain when
both endpoints move. Next: use the bound for the restarted action law. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Filter Set
open scoped ContDiff Topology

/-- On a compact slow-time interval the drift gain is bounded and jointly
Lipschitz in its two endpoints. The bound also handles reverse and empty
intervals. -/
theorem gain_shift {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    ∃ C : ℝ, 0<C ∧
      (∀ a∈Icc 0 T, ∀ b∈Icc 0 T, Real.exp (∫ x in a..b, f x) ≤ C) ∧
      ∀ a∈Icc 0 T, ∀ b∈Icc 0 T, ∀ c∈Icc 0 T, ∀ d∈Icc 0 T,
        |Real.exp (∫ x in a..b, f x) - Real.exp (∫ x in c..d, f x)| ≤
          C*(|a-c|+|b-d|) := by
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let K := max 1 M
  have kp : 0<K := zero_lt_one.trans_le (le_max_left ..)
  have interval {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) : uIcc a b ⊆ Icc 0 T :=
    uIcc_subset_Icc ha hb
  have reg {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
      IntervalIntegrable f MeasureTheory.volume a b := (hf.mono (interval ha hb)).intervalIntegrable
  have est {a b : ℝ} (ha : a∈Icc 0 T) (hb : b∈Icc 0 T) : |∫ x in a..b, f x| ≤ K*|b-a| := by
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun z hz => (hm z (interval ha hb (uIoc_subset_uIcc hz))).trans (le_max_right ..))
  let S := Icc (-(K*T)) (K*T)
  have bound {a b : ℝ} (ha : a∈Icc 0 T) (hb : b∈Icc 0 T) : (∫ x in a..b, f x) ∈ S := by
    apply abs_le.mp ((est ha hb).trans (mul_le_mul_of_nonneg_left _ kp.le))
    exact abs_le.mpr ⟨by linarith [hb.1,ha.2],by linarith [ha.1,hb.2]⟩
  have loc : LocallyLipschitzOn S Real.exp := by
    intro x _
    obtain ⟨L,V,mem,lip⟩ := (Real.contDiff_exp.contDiffAt (n:=1) (x:=x)).exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds mem,lip⟩
  obtain ⟨L,lip⟩ := loc.exists_lipschitzOnWith_of_compact isCompact_Icc
  let C := max (Real.exp (K*T)) ((L:ℝ)*K)
  refine ⟨C,(Real.exp_pos _).trans_le (le_max_left ..),?_,?_⟩
  · intro a ha b hb
    exact (Real.exp_le_exp.mpr (bound ha hb).2).trans (le_max_left ..)
  · intro a ha b hb c hc d hd
    have est' : |(∫ x in a..b, f x) - (∫ x in c..d, f x)| ≤ K*(|a-c|+|b-d|) := by
      rw [intervalIntegral.integral_interval_sub_interval_comm (reg ha hb) (reg hc hd) (reg ha hc)]
      have E := (abs_sub _ _).trans (add_le_add (est ha hc) (est hb hd))
      simpa only [abs_sub_comm c a,abs_sub_comm d b,mul_add] using E
    have res := lip.norm_sub_le (bound ha hb) (bound hc hd)
    simp only [Real.norm_eq_abs] at res
    exact (res.trans (mul_le_mul_of_nonneg_left est' L.coe_nonneg)).trans
      ((mul_assoc (L:ℝ) K _).symm.le.trans (mul_le_mul_of_nonneg_right
        (le_max_right ..) (add_nonneg (abs_nonneg _) (abs_nonneg _))))

#print axioms gain_shift
end EoS.R5.FermiCore

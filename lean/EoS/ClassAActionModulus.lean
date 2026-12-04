module

public import EoS.ClassAAction
public import EoS.SeedR2ActionDriftStatement

@[expose] public section
noncomputable section
namespace EoS.ClassA

private theorem enlarge_interval {H L : ℝ} (h : H ≤ L) (f : ℝ → ℝ)
    (hc : Continuous f) (hs : ∀ t, t ≤ -(2*(H+1)) ∨ 4*(H+1) ≤ t → f t = 0) :
    (∫ t in -(2*(H+1))..4*(H+1), f t) = ∫ t in -(2*(L+1))..4*(L+1), f t := by
  have intf (a b : ℝ) := hc.intervalIntegrable (μ := MeasureTheory.volume) a b
  have left : (∫ t in -(2*(L+1))..(-(2*(H+1))), f t) = 0 := by
    calc
      _ = ∫ _ in -(2*(L+1))..(-(2*(H+1))), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le (by linarith)]
        exact fun t ht => hs t (Or.inl ht.2)
      _ = 0 := intervalIntegral.integral_zero
  have right : (∫ t in 4*(H+1)..4*(L+1), f t) = 0 := by
    calc
      _ = ∫ _ in 4*(H+1)..4*(L+1), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le (by linarith)]
        exact fun t ht => hs t (Or.inr ht.1)
      _ = 0 := intervalIntegral.integral_zero
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intf (-(2*(L+1))) (-(2*(H+1)))) (intf _ (4*(L+1))), left, zero_add]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intf (-(2*(H+1))) (4*(H+1))) (intf _ (4*(L+1))), right, add_zero]

private theorem continuous_momentum (H : ℝ) : Continuous (levelMomentum H) := by
  unfold levelMomentum frozenV
  fun_prop

private theorem level_support {H : ℝ} (h : 0 ≤ H) (t : ℝ)
    (ht : t ≤ -(2*(H+1)) ∨ 4*(H+1) ≤ t) : levelMomentum H t = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  rcases ht with left | right
  · unfold frozenV
    linarith [Real.exp_pos (2*t)]
  · have hh := potential_right t (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ t-4 by linarith) (show 0 ≤ t+2 by linarith)]

theorem levelAction_entry {E : ℝ} (hE : 1 ≤ E) : levelAction (frozenV (-E)) = seedAction E := by
  have h : E ≤ frozenV (-E) := by unfold frozenV; linarith [Real.exp_pos (2*(-E))]
  unfold levelAction seedAction
  congr 1
  exact (enlarge_interval h _ (continuous_momentum (frozenV (-E))) (entry_action E hE).1).symm

private theorem sqrt_diff_le {a b : ℝ} (hab : b ≤ a) :
    Real.sqrt a - Real.sqrt b ≤ Real.sqrt (a-b) := by
  by_cases hb : 0 ≤ b
  · apply Real.le_sqrt_of_sq_le
    have H := Real.sqrt_le_sqrt hab
    nlinarith only [Real.sq_sqrt hb, Real.sq_sqrt (hb.trans hab),
      mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr H)]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hb), sub_zero]
    apply Real.sqrt_le_sqrt; linarith

private theorem momentum_diff (H H' t : ℝ) :
    |levelMomentum H t-levelMomentum H' t| ≤ Real.sqrt (2*|H-H'|) := by
  unfold levelMomentum
  rcases le_total H' H with h | h
  · have ord : 2*(H'-frozenV t) ≤ 2*(H-frozenV t) := by linarith
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt ord)), abs_of_nonneg (sub_nonneg.mpr h)]
    convert sqrt_diff_le ord using 2; ring
  · have ord : 2*(H-frozenV t) ≤ 2*(H'-frozenV t) := by linarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt ord)),
        abs_sub_comm H H', abs_of_nonneg (sub_nonneg.mpr h)]
    convert sqrt_diff_le ord using 2; ring

/-- Compare the two areas on a common interval containing both momentum
graphs. The square-root modulus includes the motion of the turning points. -/
theorem levelAction_modulus {H H' L : ℝ} (hH : 0 ≤ H) (hH' : 0 ≤ H')
    (hL : H ≤ L) (hL' : H' ≤ L) :
    |levelAction H - levelAction H'| ≤ 6*(L+1)*Real.sqrt (2*|H-H'|)/Real.pi := by
  unfold levelAction
  rw [enlarge_interval hL _ (continuous_momentum _) (level_support hH),
      enlarge_interval hL' _ (continuous_momentum _) (level_support hH'),
      ← sub_div, abs_div, abs_of_pos Real.pi_pos]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  rw [← intervalIntegral.integral_sub
    ((continuous_momentum H).intervalIntegrable _ _)
    ((continuous_momentum H').intervalIntegrable _ _)]
  have est := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -(2*(L+1))) (b := 4*(L+1)) (C := Real.sqrt (2*|H-H'|))
    (f := fun t => levelMomentum H t-levelMomentum H' t)
    (fun t _ => (Real.norm_eq_abs _).trans_le (momentum_diff H H' t))
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 4*(L+1)- -(2*(L+1)) by linarith)] at est
  linarith

end EoS.ClassA

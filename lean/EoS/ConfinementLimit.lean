module

public import EoS.Prelude

@[expose] public section

noncomputable section
open Filter Topology

namespace EoS.Confinement

def energy (ε q y : ℝ) : ℝ :=
  q - 2 * ε * Real.log q + (y ^ 2 + y) - Real.log (1 + 2 * y) / 2

/-- In every tail the amplitude reaches ε. Otherwise the valley coordinate
    increases by at least ε/4 per step while remaining in a bounded interval. -/
private theorem recurrent_amplitude {ε : ℝ} (hε : 0 < ε) (q y : ℕ → ℝ)
    (hy : ∀ k, |y k| ≤ 1 / 4)
    (hr : ∀ k, y (k + 1) = y k + (1 + 2 * y k) * (ε - q k / 2)) (n : ℕ) :
    ∃ k ≥ n, ε ≤ q k := by
  by_contra! h
  have grow (j : ℕ) : y n + j * (ε / 4) ≤ y (n + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hq := h (n + j) (by omega)
      have hfac := (abs_le.mp (hy (n + j))).1
      have hp := mul_nonneg (show 0 ≤ 1 + 2 * y (n+j) - 1/2 by linarith)
        (show 0 ≤ ε - q (n+j) / 2 by linarith)
      rw [Nat.cast_succ]
      change y n + ((j : ℝ) + 1) * (ε/4) ≤ y ((n+j)+1)
      rw [hr (n+j)]
      nlinarith
  obtain ⟨j, hj⟩ := exists_nat_gt (2 / ε)
  have hj' := (div_lt_iff₀ hε).mp hj
  linarith [grow j, (abs_le.mp (hy n)).1, (abs_le.mp (hy (n+j))).2]

private theorem abs_limit_of_square {f : ℕ → ℝ}
    (h : Tendsto (fun n => f n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => |f n|) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp h

/-- Confinement and the one-step energy bound force both coordinates to their
    balanced values. The logarithm at small amplitude is handled by bounding
    the energy on the recurrent times and then using monotonicity. -/
theorem tendsto_of_energy_step {ε : ℝ} (hε : 0 < ε) (q y : ℕ → ℝ)
    (hq : ∀ k, 0 < q k) (hy : ∀ k, |y k| ≤ 1 / 4)
    (_hx : ∀ k, q (k+1) = q k * (1 + y k + (y k)^2)^2)
    (hr : ∀ k, y (k+1) = y k + (1 + 2 * y k) * (ε - q k / 2))
    (hE : ∀ k, q k * (y k + (y k)^2)^2 + (y (k+1) - y k)^2 ≤
      energy ε (q (k+1)) (y (k+1)) - energy ε (q k) (y k)) :
    Tendsto q atTop (𝓝 (2*ε)) ∧ Tendsto y atTop (𝓝 0) ∧
      Tendsto (fun k => energy ε (q k) (y k)) atTop (𝓝 (energy ε (2*ε) 0)) := by
  let e (k : ℕ) := energy ε (q k) (y k)
  have nonneg (k : ℕ) : 0 ≤ q k * (y k + (y k)^2)^2 :=
    mul_nonneg (hq k).le (sq_nonneg _)
  have mono : Monotone e := monotone_nat_of_le_succ (fun k => by
    change energy ε (q k) (y k) ≤ energy ε (q (k+1)) (y (k+1))
    linarith [hE k, nonneg k, sq_nonneg (y (k+1) - y k)])
  have bdd : BddAbove (Set.range e) := by
    refine ⟨2*ε + 3 - 2*ε*Real.log ε - Real.log (1/2) / 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨k, hk, hkq⟩ := recurrent_amplitude hε q y hy hr n
    apply (mono hk).trans
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hy k)
    have hnext := (abs_le.mp (hy (k+1))).1
    have fac : 1/2 ≤ 1 + 2 * y k := by linarith
    have boundq : q k ≤ 2*ε + 2 := by
      by_contra! hx
      nlinarith [hr k, mul_nonneg (sub_nonneg.mpr fac)
        (show 0 ≤ q k / 2 - ε by linarith)]
    have logq := Real.log_le_log hε hkq
    have logy := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) fac
    change energy ε (q k) (y k) ≤ _
    unfold energy
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo),
      mul_nonneg hε.le (sub_nonneg.mpr logq)]
  have he := tendsto_atTop_ciSup mono bdd
  have de : Tendsto (fun k => e (k+1) - e k) atTop (𝓝 0) := by
    simpa using ((tendsto_add_atTop_iff_nat 1).mpr he).sub he
  have dy : Tendsto (fun k => |y (k+1) - y k|) atTop (𝓝 0) :=
    abs_limit_of_square (squeeze_zero (fun k => sq_nonneg _) (fun k => by
      change (y (k+1) - y k)^2 ≤ energy ε (q (k+1)) (y (k+1)) - energy ε (q k) (y k)
      linarith [hE k, nonneg k]) de)
  have hqLim : Tendsto q atTop (𝓝 (2*ε)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _)
      (g := fun k => 4 * |y (k+1) - y k|)
    · intro k
      have hlo := (abs_le.mp (hy k)).1
      have hfactor : 1/2 ≤ 1 + 2*y k := by linarith
      have eqn : y (k+1) - y k = (1 + 2*y k) * (-(q k - 2*ε)) / 2 := by
        rw [hr]; ring
      rw [Real.norm_eq_abs, eqn, abs_div, abs_mul, abs_neg,
        abs_of_nonneg (by linarith : 0 ≤ 1 + 2*y k)]
      norm_num
      nlinarith [mul_nonneg (sub_nonneg.mpr hfactor) (abs_nonneg (q k - 2*ε))]
    · simpa using dy.const_mul 4
  have weighted : Tendsto (fun k => q k * (y k + (y k)^2)^2) atTop (𝓝 0) :=
    squeeze_zero nonneg (fun k => by
      change _ ≤ energy ε (q (k+1)) (y (k+1)) - energy ε (q k) (y k)
      linarith [hE k, sq_nonneg (y (k+1) - y k)]) de
  have hsquare : Tendsto (fun k => (y k + (y k)^2)^2) atTop (𝓝 0) := by
    have divided := weighted.div hqLim (by positivity)
    change Tendsto (fun k => q k * (y k + (y k)^2)^2 / q k) atTop (𝓝 (0 / (2*ε))) at divided
    simpa only [mul_div_cancel_left₀ _ (hq _).ne', zero_div] using divided
  have ha := abs_limit_of_square hsquare
  have hyLim : Tendsto y atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero (fun k => abs_nonneg _) (g := fun k => 2 * |y k + (y k)^2|)
    · intro k
      have hlo := (abs_le.mp (hy k)).1
      rw [show y k + (y k)^2 = y k * (1 + y k) by ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ 1 + y k)]
      nlinarith [mul_nonneg (abs_nonneg (y k)) (show 0 ≤ 1 + y k - 1/2 by linarith)]
    · simpa using ha.const_mul 2
  refine ⟨hqLim, hyLim, ?_⟩
  unfold energy
  have hl := hqLim.log (by positivity)
  have hly := ((hyLim.const_mul 2).const_add 1).log (by norm_num)
  exact (((hqLim.sub (hl.const_mul (2*ε))).add ((hyLim.pow 2).add hyLim)).sub
    (hly.div_const 2))

/-- The balanced orbit at ε = 1/10 supplies every hypothesis above. -/
theorem balanced_limit_example :
    Tendsto (fun _ : ℕ => (1/5 : ℝ)) atTop (𝓝 (2*(1/10 : ℝ))) ∧
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun _ : ℕ => energy (1/10) (1/5) 0) atTop
        (𝓝 (energy (1/10) (2*(1/10)) 0)) := by
  apply tendsto_of_energy_step (ε := 1/10) (by norm_num)
    (fun _ => 1/5) (fun _ => 0)
  all_goals intro k; norm_num

#print axioms tendsto_of_energy_step
#print axioms balanced_limit_example

end EoS.Confinement

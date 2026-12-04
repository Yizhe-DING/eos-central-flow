module

public import EoS.Prelude

@[expose] public section
noncomputable section
namespace EoS.Sliding

/-- Energy of the rescaled amplitude and normal displacement at multiplier `b`. -/
def slidingEnergy (u q b : ℝ) : ℝ :=
  u ^ 2 / 2 + q / 4 - b / 2 * Real.log (q / 2)

private theorem log_amplitude_upper {q : ℝ} (hq : 0 < q) :
    Real.log (q / 2) ≤ q / 8 + 1 := by
  have hdiv : q / 2 = (q / 8) * (2 : ℝ) ^ 2 := by ring
  rw [hdiv, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
  have h₁ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q / 8 by positivity)
  have h₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at *
  linarith

private theorem sublevel {u q b : ℝ} (hq : 0 < q) (hb : 1 ≤ b) (hb' : b ≤ 2)
    (hE : slidingEnergy u q b ≤ 2) :
    |u| ≤ 3 ∧ q ≤ 24 ∧ |Real.log (q / 2)| ≤ 4 := by
  unfold slidingEnergy at hE
  have hlog := log_amplitude_upper hq
  have hweighted : b / 2 * Real.log (q / 2) ≤ q / 8 + 1 := calc
    _ ≤ b / 2 * (q / 8 + 1) := mul_le_mul_of_nonneg_left hlog (by linarith)
    _ ≤ 1 * (q / 8 + 1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := one_mul _
  have hco : u ^ 2 / 2 + q / 8 ≤ 3 := by linarith
  have hu : |u| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u + 3), sq_nonneg (u - 3)]
  have hq' : q ≤ 24 := by nlinarith [sq_nonneg u]
  refine ⟨hu, hq', abs_le.mpr ⟨?_, by linarith⟩⟩
  by_contra! h
  have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb)
    (show Real.log (q / 2) ≤ 0 by linarith)
  nlinarith [sq_nonneg u]

private theorem initial_energy {q : ℝ} (hq : 1 ≤ q) (hq' : q ≤ 3) :
    slidingEnergy 0 q 1 ≤ 11 / 8 := by
  have hlog := Real.log_le_log (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 : ℝ) / 2 ≤ q / 2 by linarith)
  rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at hlog
  have h₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  unfold slidingEnergy
  norm_num at *
  linarith

private theorem log_step {w : ℝ} (hw : |w| ≤ 1 / 4) :
    0 < 1 + w ∧ w - Real.log (1 + w) ≤ 2 * w ^ 2 ∧ |Real.log (1 + w)| ≤ 1 / 2 := by
  obtain ⟨hl, hh⟩ := abs_le.mp hw
  have hp : 0 < 1 + w := by linarith
  have hu := Real.log_le_sub_one_of_pos hp
  have hrec := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hrec
  have hmul := mul_le_mul_of_nonneg_right hrec hp.le
  have hcancel : (1 + w)⁻¹ * (1 + w) = 1 := inv_mul_cancel₀ hp.ne'
  have hquad : (w - Real.log (1 + w)) * (1 + w) ≤ w ^ 2 := by
    nlinarith only [hmul, hcancel]
  have hrem : w - Real.log (1 + w) ≤ 2 * w ^ 2 := by
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [hquad, mul_nonneg (sq_nonneg w) (show 0 ≤ 1 + 2*w by linarith)]
  have hsmall : w ^ 2 ≤ (1 / 4 : ℝ)^2 := sq_le_sq' hl hh
  exact ⟨hp, hrem, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem energy_step {δ u q b : ℝ}
    (hd : 0 < δ) (hs : δ ≤ 1/16) (hq : 0 < q) (hb : 1 ≤ b) (hb' : b ≤ 2)
    (hE : slidingEnergy u q b ≤ 2) :
    let du := δ * (b - q / 2) - δ ^ 2 * u * q
    let w := δ * u + δ ^ 2 * u ^ 2
    let db := δ ^ 2 * (1 + δ * u)
    0 < q * (1 + w) ^ 2 ∧ 0 ≤ db ∧ db ≤ 2 * δ ^ 2 ∧
      slidingEnergy (u + du) (q * (1 + w)^2) (b + db) ≤
        slidingEnergy u q b + 400 * δ ^ 2 := by
  intro du w db
  obtain ⟨hu, hq', hlog⟩ := sublevel hq hb hb' hE
  have hδu : |δ * u| ≤ 3 * δ := by
    rw [abs_mul, abs_of_pos hd, mul_comm 3]
    exact mul_le_mul_of_nonneg_left hu hd.le
  obtain ⟨hδul, hδuu⟩ := abs_le.mp hδu
  have hfac : 0 ≤ 1 + δ * u := by linarith
  have hfac' : 1 + δ * u ≤ 4 / 3 := by linarith
  have hw : |w| ≤ 4 * δ := calc
    _ = |δ * u| * (1 + δ * u) := by
      rw [show w = (δ*u)*(1+δ*u) by dsimp [w]; ring, abs_mul, abs_of_nonneg hfac]
    _ ≤ (3 * δ) * (4 / 3) := mul_le_mul hδu hfac' hfac (by positivity)
    _ = _ := by ring
  have hw' : |w| ≤ 1/4 := by linarith
  obtain ⟨hwp, hrem, hlw⟩ := log_step hw'
  have hdufac : 0 ≤ 1/2 + δ*u := by linarith
  have hduprod : (1/2 + δ*u) * q ≤ (11/16 : ℝ)*24 :=
    mul_le_mul (by linarith) hq' hq.le (by norm_num)
  have hdu' : |b - (1/2 + δ*u)*q| ≤ 19 :=
    abs_le.mpr ⟨by linarith, by linarith [mul_nonneg hdufac hq.le]⟩
  have hdu : |du| ≤ 19*δ := calc
    _ = δ * |b - (1/2 + δ*u)*q| := by
      rw [show du = δ * (b - (1/2 + δ*u)*q) by dsimp [du]; ring,
        abs_mul, abs_of_pos hd]
    _ ≤ δ * 19 := mul_le_mul_of_nonneg_left hdu' hd.le
    _ = _ := mul_comm _ _
  have hdb : 0 ≤ db := mul_nonneg (sq_nonneg δ) hfac
  have hdb' : db ≤ 2*δ^2 := by
    dsimp [db]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg δ)
  have hnew : 0 < q * (1+w)^2 := by positivity
  have hlognew : Real.log (q * (1+w)^2 / 2) =
      Real.log (q/2) + 2 * Real.log (1+w) := by
    rw [show q*(1+w)^2/2 = q/2*(1+w)^2 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hloglow : -5 ≤ Real.log (q * (1+w)^2 / 2) := by
    rw [hlognew]
    linarith [(abs_le.mp hlog).1, (abs_le.mp hlw).1]
  have hid : slidingEnergy (u+du) (q*(1+w)^2) (b+db) - slidingEnergy u q b =
      -(δ^2*u^2*(b+q/2)) + du^2/2 + q*w^2/4 +
        b*(w - Real.log (1+w)) - db/2 * Real.log (q*(1+w)^2/2) := by
    unfold slidingEnergy
    rw [hlognew]
    dsimp [du, db, w]
    ring
  have hdusq := sq_le_sq' (abs_le.mp hdu).1 (abs_le.mp hdu).2
  have hwsq := sq_le_sq' (abs_le.mp hw).1 (abs_le.mp hw).2
  have hqw : q*w^2 ≤ 24*(4*δ)^2 := mul_le_mul hq' hwsq (sq_nonneg w) (by norm_num)
  have hbw : b*(w - Real.log (1+w)) ≤ 2*(2*(4*δ)^2) := calc
    _ ≤ b * (2*w^2) := mul_le_mul_of_nonneg_left hrem (by linarith)
    _ ≤ 2 * (2*(4*δ)^2) := mul_le_mul hb' (by linarith) (by positivity) (by norm_num)
  have hterm : db * (-Real.log (q*(1+w)^2/2)) ≤ (2*δ^2)*5 := calc
    _ ≤ db * 5 := mul_le_mul_of_nonneg_left (by linarith) hdb
    _ ≤ (2*δ^2)*5 := mul_le_mul_of_nonneg_right hdb' (by norm_num)
  have hgood : 0 ≤ δ^2*u^2*(b+q/2) := by positivity
  refine ⟨hnew, hdb, hdb', ?_⟩
  nlinarith only [hid, hgood, hdusq, hqw, hbw, hterm, sq_nonneg δ]

/-- Uniform confinement through a fixed interval of slow time, from initial data. -/
theorem energy_bounds {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/16)
    (u q b : ℕ → ℝ) (hu0 : u 0 = 0) (hq0 : 1 ≤ q 0)
    (hq0' : q 0 ≤ 3) (hb0 : b 0 = 1)
    (hu : ∀ k, u (k+1) = u k + δ*(b k - q k/2) - δ^2*u k*q k)
    (hq : ∀ k, q (k+1) = q k*(1+(δ*u k+δ^2*(u k)^2))^2)
    (hb : ∀ k, b (k+1) = b k + δ^2*(1+δ*u k)) :
    ∀ k : ℕ, (k:ℝ)*δ^2 ≤ 1/1000 →
      |u k| ≤ 3 ∧ q k ≤ 24 ∧ 1 ≤ b k ∧ b k ≤ 2 := by
  have inv (k : ℕ) (hk : (k : ℝ)*δ^2 ≤ 1/1000) :
      0 < q k ∧ 1 ≤ b k ∧ b k ≤ 1 + 2*((k:ℝ)*δ^2) ∧
      slidingEnergy (u k) (q k) (b k) ≤ 11/8 + 400*((k:ℝ)*δ^2) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, hu0, hb0]
      exact ⟨by linarith, le_rfl, le_rfl, initial_energy hq0 hq0'⟩
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at hk ⊢
      obtain ⟨hqp, hblo, hbhi, he⟩ := ih (by linarith [sq_nonneg δ])
      have hbb : b k ≤ 2 := by linarith [sq_nonneg δ]
      have hee : slidingEnergy (u k) (q k) (b k) ≤ 2 := by linarith [sq_nonneg δ]
      obtain ⟨hqp', hdb, hdb', he'⟩ := energy_step hd hs hqp hblo hbb hee
      rw [hq k, hb k, hu k]
      rw [show u k + δ*(b k-q k/2)-δ^2*u k*q k =
          u k + (δ*(b k-q k/2)-δ^2*u k*q k) by ring]
      exact ⟨hqp', by linarith, by linarith, by linarith⟩
  intro k hk
  obtain ⟨hqp, hblo, hbhi, he⟩ := inv k hk
  have hbb : b k ≤ 2 := by linarith
  obtain ⟨hub, hqb, _⟩ := sublevel hqp hblo hbb (show slidingEnergy (u k) (q k) (b k) ≤ 2 by linarith)
  exact ⟨hub, hqb, hblo, hbb⟩

#print axioms energy_bounds
end EoS.Sliding

module

public import EoS.Confinement

@[expose] public section
noncomputable section
namespace EoS.Confinement

/-- Ratio of the observed square amplitude to its balance value. -/
def scaledQ (ε x₀ : ℝ) (k : ℕ) : ℝ := (orbit ε (x₀,0) k).1^2 / (2*ε)

/-- Slow displacement in units of the oscillation width. -/
def scaledY (ε x₀ : ℝ) (k : ℕ) : ℝ := (orbit ε (x₀,0) k).2 / Real.sqrt ε

theorem oscillation_recurrences {ε : ℝ} (he : 0 < ε) (x₀ : ℝ) (k : ℕ) :
    let δ := Real.sqrt ε
    let u := scaledY ε x₀ k
    let q := scaledQ ε x₀ k
    scaledQ ε x₀ (k+1) = q*(1+(δ*u+δ^2*u^2))^2 ∧
      scaledY ε x₀ (k+1) = u+δ*(1+2*δ*u)*(1-q) := by
  have hd := Real.sqrt_pos.mpr he
  have heq := Real.sq_sqrt he.le
  dsimp only [scaledQ, scaledY, orbit]
  rw [step_eq]
  dsimp only
  constructor
  · field_simp
    ring
  · generalize (orbit ε (x₀,0) k).1 = x
    generalize (orbit ε (x₀,0) k).2 = y
    generalize hroot : Real.sqrt ε = d
    rw [hroot] at hd heq
    rw [← heq]
    field_simp

/-- The first-order changes in the quadratic and logarithmic terms cancel. -/
def oscillatorEnergy (u q : ℝ) := u^2+q-Real.log q

private theorem osc_initial : 7/3 ≤ oscillatorEnergy 0 4 ∧ oscillatorEnergy 0 4 ≤ 3 := by
  have hlog : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have hlog' : Real.log 2 = Real.log (3/2) + Real.log (4/3) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h₁ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3/2 by norm_num)
  have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4/3 by norm_num)
  have h₃ := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  unfold oscillatorEnergy
  constructor <;> norm_num at * <;> linarith

private theorem osc_sublevel {u q : ℝ} (hq : 0 < q) (h : oscillatorEnergy u q ≤ 4) :
    |u| ≤ 2 ∧ q ≤ 8 := by
  unfold oscillatorEnergy at h
  have hlog := Real.log_le_sub_one_of_pos hq
  have hhalf := Real.log_le_sub_one_of_pos (show 0<q/2 by positivity)
  have htwo := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  rw [Real.log_div hq.ne' two_ne_zero] at hhalf
  exact ⟨abs_le_of_sq_le_sq (by linarith) (by norm_num), by nlinarith [sq_nonneg u]⟩

private theorem osc_noncentral {u q : ℝ} (he : 2 ≤ oscillatorEnergy u q)
    (hl : 3/4 ≤ q) (hh : q ≤ 5/4) : 1/2 ≤ |u| := by
  have hlog := Real.log_le_log (show (0:ℝ)<3/4 by norm_num) hl
  have hlow := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<3/4 by norm_num)
  unfold oscillatorEnergy at he
  norm_num at hlow
  apply (sq_le_sq₀ (by norm_num) (abs_nonneg u)).mp
  rw [sq_abs]
  linarith

private theorem osc_drift {δ u q : ℝ}
    (hd : 0 < δ) (hs : δ ≤ 1/1000) (hq : 0 < q) (he : oscillatorEnergy u q ≤ 4) :
    let du := δ*(1+2*δ*u)*(1-q)
    let w := δ*u+δ^2*u^2
    0 < q*(1+w)^2 ∧
    |oscillatorEnergy (u+du) (q*(1+w)^2) - oscillatorEnergy u q| ≤ 10000*δ^2 := by
  intro du w
  obtain ⟨hu, hq'⟩ := osc_sublevel hq he
  have hδu : |δ*u| ≤ 2*δ := by
    rw [abs_mul, abs_of_pos hd, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hu hd.le
  obtain ⟨hdul, hduu⟩ := abs_le.mp hδu
  have hfac : 0 ≤ 1+δ*u := by linarith
  have hw : |w| ≤ 3*δ := calc
    _ = |δ*u| * (1+δ*u) := by
      rw [show w = (δ*u)*(1+δ*u) by dsimp [w]; ring, abs_mul, abs_of_nonneg hfac]
    _ ≤ (2*δ)*(3/2) := mul_le_mul hδu (by linarith) hfac (by positivity)
    _ = _ := by ring
  obtain ⟨hwl, hwu⟩ := abs_le.mp hw
  have hp : 0 < 1+w := by linarith
  have hqs : |1-q| ≤ 7 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdu : |du| ≤ 14*δ := calc
    _ = δ * |1+2*δ*u| * |1-q| := by dsimp [du]; rw [abs_mul, abs_mul, abs_of_pos hd]
    _ ≤ (δ*2)*7 := mul_le_mul
      (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hd.le)
      hqs (abs_nonneg _) (by positivity)
    _ = _ := by ring
  have hcancel : (1+w)⁻¹*(1+w)=1 := inv_mul_cancel₀ hp.ne'
  have hlog := Real.log_le_sub_one_of_pos hp
  have hrec := mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos hp) hp.le
  have hrem : w - Real.log (1+w) ≤ 2*w^2 := by
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [hrec,hcancel,mul_nonneg (sq_nonneg w) (show 0 ≤ 1+2*w by linarith)]
  have hid : oscillatorEnergy (u+du) (q*(1+w)^2) - oscillatorEnergy u q =
      2*δ^2*u^2*(1-q) + du^2 + q*w^2 + 2*(w - Real.log (1+w)) := by
    unfold oscillatorEnergy
    rw [Real.log_mul hq.ne' (pow_ne_zero _ hp.ne'), Real.log_pow]
    dsimp [du, w]
    ring
  have hf : |2*δ^2*u^2*(1-q)| ≤ 56*δ^2 := calc
    _ = (2*δ^2)*u^2*|1-q| := by rw [abs_mul, abs_of_nonneg (by positivity : 0≤2*δ^2*u^2)]
    _ ≤ ((2*δ^2)*4)*7 := mul_le_mul
      (mul_le_mul_of_nonneg_left (by nlinarith [(sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2)]) (by positivity))
      hqs (abs_nonneg _) (by positivity)
    _ = _ := by ring
  have hwsq := sq_le_sq' hwl hwu
  have hqw : q*w^2 ≤ 8*(3*δ)^2 := mul_le_mul hq' hwsq (sq_nonneg w) (by norm_num)
  have hdusq := sq_le_sq' (abs_le.mp hdu).1 (abs_le.mp hdu).2
  refine ⟨by positivity, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith only [hid, (abs_le.mp hf).1, hlog, sq_nonneg du,
      mul_nonneg hq.le (sq_nonneg w), sq_nonneg δ]
  · nlinarith only [hid, (abs_le.mp hf).2, hrem, hdusq, hwsq, hqw, sq_nonneg δ]

/-- Both sides of the energy estimate follow from the raw GD initial condition. -/
theorem oscillation_energy_bounds {ε x₀ : ℝ} (he : 0 < ε) (hs : Real.sqrt ε ≤ 1/1000)
    (hx : x₀^2 = 8*ε) (k : ℕ) (hk : (k : ℝ)*ε ≤ 1/40000) :
    Real.exp (-4) ≤ scaledQ ε x₀ k ∧
      2 ≤ oscillatorEnergy (scaledY ε x₀ k) (scaledQ ε x₀ k) ∧
      oscillatorEnergy (scaledY ε x₀ k) (scaledQ ε x₀ k) ≤ 4 := by
  let u := scaledY ε x₀
  let q := scaledQ ε x₀
  have hd := Real.sqrt_pos.mpr he
  have hsquare := Real.sq_sqrt he.le
  have inv (n : ℕ) (hn : (n:ℝ)*ε ≤ 1/40000) :
      0 < q n ∧ 7/3-10000*((n:ℝ)*ε) ≤ oscillatorEnergy (u n) (q n) ∧
      oscillatorEnergy (u n) (q n) ≤ 3+10000*((n:ℝ)*ε) := by
    induction n with
    | zero =>
      have hq : q 0 = 4 := by dsimp [q, scaledQ, orbit]; rw [hx]; field_simp; ring
      have hu : u 0 = 0 := by simp [u, scaledY, orbit]
      rw [hq, hu]
      simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, add_zero]
      exact ⟨by norm_num, osc_initial⟩
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at hn ⊢
      obtain ⟨hqp, hl, hh⟩ := ih (by linarith)
      have hee : oscillatorEnergy (u n) (q n) ≤ 4 := by linarith
      obtain ⟨hqp', hE⟩ := osc_drift hd hs hqp hee
      obtain ⟨hqn, hun⟩ := oscillation_recurrences he x₀ n
      change q (n+1) = _ at hqn
      change u (n+1) = _ at hun
      rw [hqn, hun]
      rw [show 10000*(Real.sqrt ε)^2 = 10000*ε by rw [hsquare]] at hE
      obtain ⟨hlo, hhi⟩ := abs_le.mp hE
      exact ⟨hqp', by linarith, by linarith⟩
  obtain ⟨hqp,hl,hh⟩ := inv k hk
  have hlow : 2 ≤ oscillatorEnergy (u k) (q k) := by linarith
  have hhigh : oscillatorEnergy (u k) (q k) ≤ 4 := by linarith
  have hlog : -4 ≤ Real.log (q k) := by
    unfold oscillatorEnergy at hhigh
    nlinarith [sq_nonneg (u k)]
  exact ⟨(Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hqp), hlow, hhigh⟩

/-- Slow-time confinement together with a positive lower bound on the rescaled
displacement whenever the normal variance stays close to its balance value. -/
theorem oscillation_bounds {ε x₀ : ℝ} (he : 0 < ε) (hs : Real.sqrt ε ≤ 1/1000)
    (hx : x₀^2 = 8*ε) (k : ℕ) (hk : (k : ℝ)*ε ≤ 1/40000) :
    0 < scaledQ ε x₀ k ∧ scaledQ ε x₀ k ≤ 8 ∧ |scaledY ε x₀ k| ≤ 2 ∧
      (3/4 ≤ scaledQ ε x₀ k → scaledQ ε x₀ k ≤ 5/4 → 1/2 ≤ |scaledY ε x₀ k|) := by
  obtain ⟨hl, hlow, hhigh⟩ := oscillation_energy_bounds he hs hx k hk
  have hqp := (Real.exp_pos _).trans_le hl
  obtain ⟨hub,hqb⟩ := osc_sublevel hqp hhigh
  exact ⟨hqp, hqb, hub, osc_noncentral hlow⟩

#print axioms oscillation_bounds
end EoS.Confinement

module

public import EoS.Delay

@[expose] public section

noncomputable section
namespace EoS.Delay

/-- One step of logarithmic amplification of the critical coordinate. -/
private theorem log_multiplier_bounds {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/4) :
    v/2 ≤ Real.log (1+v+v^2) ∧ Real.log (1+v+v^2) ≤ 2*v := by
  have p : 0 < 1+v+v^2 := by positivity
  have hv1 : 0 ≤ 1-v := by linarith
  have inv : 1/(1+v+v^2) ≤ 1-v/2 := (div_le_iff₀ p).2 (by
    nlinarith [mul_nonneg (sq_nonneg v) hv1])
  have lower := Real.one_sub_inv_le_log_of_pos p
  rw [inv_eq_one_div] at lower
  constructor
  · linarith
  · nlinarith [Real.log_le_sub_one_of_pos p, mul_nonneg hv hv1]

/-- Up to and including the last update from a subthreshold iterate, control
    the true sharpness drift and the accumulated logarithm of its multiplier. -/
private theorem prehit_bounds {ε : ℝ} {a y : ℕ → ℝ} (he : 0 < ε) (hy : y 0 = 0)
    (ha : ∀ j, 0 < a j)
    (ax : ∀ j, a (j+1) = (1+y j+(y j)^2)*a j)
    (yy : ∀ j, y (j+1) = y j + ε - (1+2*y j)*(a j)^2/2)
    (k : ℕ) (cap : ε*(k:ℝ) ≤ 1/4) (pre : ∀ j < k, (a j)^2 ≤ ε/4) :
    ε*(k:ℝ)/2 ≤ y k ∧ y k ≤ ε*(k:ℝ) ∧
    ε*(k:ℝ)*((k:ℝ)-1)/8 ≤ Real.log (a k)-Real.log (a 0) ∧
    Real.log (a k)-Real.log (a 0) ≤ ε*(k:ℝ)*((k:ℝ)-1) := by
  induction k with
  | zero => simp [hy]
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one] at cap
    have epos := he.le
    obtain ⟨yklo, ykhi, gklo, gkhi⟩ := ih (by linarith) (fun j hj => pre j (by omega))
    have ek : 0 ≤ ε*(k:ℝ) := by positivity
    have ylo : 0 ≤ y k := by linarith
    have yhi : y k ≤ 1/4 := by linarith
    obtain ⟨lglo,lghi⟩ := log_multiplier_bounds ylo yhi
    have pos : 0 < 1+y k+(y k)^2 := by positivity
    have damp_lo : 0 ≤ (1+2*y k)*(a k)^2 := by positivity
    have damp_hi : (1+2*y k)*(a k)^2 ≤ ε := calc
      _ ≤ 2 * (a k)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ ε := by linarith [pre k (by omega)]
    rw [ax, Real.log_mul pos.ne' (ha k).ne', yy, Nat.cast_succ]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The ceiling is chosen before observing any iterate. -/
private theorem horizon {ε L : ℝ} (he : 0 < ε) (hl : 1 ≤ L) (hsmall : ε*L ≤ 1/1024) :
    ∃ M : ℕ, (M:ℝ) ≤ 5*Real.sqrt (L/ε) ∧ ε*(M:ℝ) ≤ 1/4 ∧
      L ≤ ε*(M:ℝ)*((M:ℝ)-1)/8 ∧ ε*Real.sqrt (L/ε) = Real.sqrt (ε*L) ∧
      Real.sqrt (ε*L) ≤ 1/32 := by
  let R := Real.sqrt (L/ε)
  let W := Real.sqrt (ε*L)
  let M := ⌈4*R⌉₊ + 1
  have hL : 0 ≤ L := by linarith
  have er : ε*R^2 = L := by
    dsimp [R]; rw [Real.sq_sqrt (div_nonneg hL he.le)]; field_simp
  have e_small : ε ≤ 1/1024 := by
    have := mul_le_mul_of_nonneg_left hl he.le
    linarith
  have rp : 0 ≤ R := Real.sqrt_nonneg _
  have wp : 0 ≤ W := Real.sqrt_nonneg _
  have wl : W ≤ 1/32 := by
    apply le_of_sq_le_sq _ (by norm_num)
    dsimp [W]; rw [Real.sq_sqrt (mul_nonneg he.le hL)]; linarith
  have rwid : ε*R = W := by
    apply (sq_eq_sq₀ (mul_nonneg he.le rp) wp).mp
    dsimp [W]; rw [mul_pow, Real.sq_sqrt (mul_nonneg he.le hL)]; linear_combination ε*er
  have rlarge : 2 ≤ R := by
    apply le_of_sq_le_sq _ rp
    dsimp [R]; rw [Real.sq_sqrt (div_nonneg hL he.le)]
    apply (le_div_iff₀ he).mpr; linarith
  have mlo : 4*R+1 ≤ (M:ℝ) := by
    dsimp [M]; push_cast; linarith [Nat.le_ceil (4*R)]
  have mhi : (M:ℝ) ≤ 5*R := by
    dsimp [M]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 4*R by positivity)]
  have prod := mul_le_mul (show 4*R ≤ (M:ℝ) by linarith)
    (show 4*R ≤ (M:ℝ)-1 by linarith) (show 0 ≤ 4*R by positivity) (show 0 ≤ (M:ℝ) by positivity)
  refine ⟨M, mhi, ?_, ?_, rwid, wl⟩
  · linarith [mul_le_mul_of_nonneg_left mhi he.le]
  · nlinarith only [mul_le_mul_of_nonneg_left prod he.le, er, hl]

theorem recovery_bounds : RecoveryStatement := by
  intro ε x₀ he hx
  let A := Real.sqrt ε/2
  let L := Real.log (A / |x₀|)
  change 1 ≤ L → ε*L ≤ 1/1024 → _
  intro hl hsmall
  let a := fun k => |(thresholdOrbit ε x₀ k).x|
  let y := fun k => (thresholdOrbit ε x₀ k).y
  have apos : 0 < A := by dsimp [A]; positivity
  have asq : A^2 = ε/4 := by dsimp [A]; rw [div_pow, Real.sq_sqrt he.le]; ring
  have ax0 : a 0 = |x₀| := rfl
  have ha0 : 0 < a 0 := ax0 ▸ abs_pos.mpr hx
  have hlog : L = Real.log A - Real.log (a 0) := by
    rw [ax0]; exact Real.log_div apos.ne' (abs_pos.mpr hx).ne'
  have mp (k : ℕ) : 0 < 1+y k+(y k)^2 := by nlinarith [sq_nonneg (y k + 1/2)]
  have ax (k : ℕ) : a (k+1) = (1+y k+(y k)^2)*a k := by
    change |(step ε _).x| = _; rw [step_eq]; dsimp only
    rw [abs_mul, abs_neg, abs_of_pos (mp k)]
  have yy (k : ℕ) : y (k+1) = y k + ε - (1+2*y k)*(a k)^2/2 := by
    change (step ε _).y = _; rw [step_eq]; simp [y,a]
  have ha (k : ℕ) : 0 < a k := by
    induction k with
    | zero => exact ha0
    | succ k ih => rw [ax]; exact mul_pos (mp k) ih
  obtain ⟨M, mhi, mcap, mlo, er, wl⟩ := horizon he hl hsmall
  have pre_square {k : ℕ} (h : a k < A) : (a k)^2 ≤ ε/4 := by
    rw [← asq]; exact (sq_le_sq₀ (ha k).le apos.le).2 h.le
  have hit : ∃ j ≤ M, A ≤ a j := by
    by_contra! h
    have bounds := prehit_bounds he (show y 0 = 0 by rfl) ha ax yy M mcap
      (fun j hj => pre_square (h j hj.le))
    have lg := Real.log_lt_log (ha M) (h M le_rfl)
    linarith [bounds.2.2.1]
  obtain ⟨j,hjm,hj⟩ := hit
  have anyhit : ∃ j, A ≤ a j := ⟨j,hj⟩
  let K := Nat.find anyhit
  have hk : A ≤ a K := Nat.find_spec anyhit
  have hkm : K ≤ M := (Nat.find_min' anyhit hj).trans hjm
  have pre (i : ℕ) (hi : i < K) : a i < A := lt_of_not_ge (Nat.find_min anyhit hi)
  have kmr : (K:ℝ) ≤ M := by exact_mod_cast hkm
  have cap := (mul_le_mul_of_nonneg_left kmr he.le).trans mcap
  obtain ⟨ylo, yhi, _, khi⟩ := prehit_bounds he (show y 0 = 0 by rfl) ha ax yy K cap
    (fun j hj => pre_square (pre j hj))
  have kl : Real.sqrt (L/ε) ≤ K := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (div_nonneg (by linarith) he.le)]
    apply (div_le_iff₀ he).mpr
    have lg := Real.log_le_log apos hk
    have ek : 0 ≤ ε*(K:ℝ) := by positivity
    nlinarith only [lg,hlog,khi,ek]
  have ku := kmr.trans mhi
  have yl : (1/2)*Real.sqrt (ε*L) ≤ y K := by
    linarith [mul_le_mul_of_nonneg_left kl he.le]
  have yu : y K ≤ 5*Real.sqrt (ε*L) := by
    linarith [mul_le_mul_of_nonneg_left ku he.le]
  refine ⟨K, pre, hk, kl, ku, yl, yu, ?_, ?_⟩
  · change _ ≤ s (y K) - 2; unfold s; nlinarith [sq_nonneg (y K)]
  · change s (y K) - 2 ≤ _; unfold s
    have y0 : 0 ≤ y K := by linarith [Real.sqrt_nonneg (ε*L)]
    have yfrac : y K ≤ 1/4 := yhi.trans cap
    nlinarith [mul_nonneg y0 (show 0 ≤ 1/4-y K by linarith)]

/-- One concrete admissible choice of learning data, including the actual log ratio. -/
theorem recovery_witness :
    let ε : ℝ := 1/4096
    let x := (Real.sqrt ε/2) / Real.exp 1
    let L := Real.log ((Real.sqrt ε/2)/|x|)
    0 < ε ∧ x ≠ 0 ∧ 1 ≤ L ∧ ε*L ≤ 1/1024 := by
  let A := Real.sqrt (1/4096 : ℝ) / 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hx : 0 < A / Real.exp 1 := div_pos hA (Real.exp_pos _)
  have e : A / |A / Real.exp 1| = Real.exp 1 := by
    rw [abs_of_pos hx]; field_simp [hA.ne']
  change (0:ℝ)<1/4096 ∧ A/Real.exp 1≠0 ∧ _
  change (0:ℝ)<1/4096 ∧ A/Real.exp 1≠0 ∧ 1 ≤ Real.log (A/|A/Real.exp 1|) ∧ _
  rw [e, Real.log_exp]; exact ⟨by norm_num, hx.ne', by norm_num, by norm_num⟩

#print axioms recovery_bounds
#print axioms recovery_witness
end EoS.Delay

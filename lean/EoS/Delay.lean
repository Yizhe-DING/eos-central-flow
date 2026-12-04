module

public import EoS.Statements

@[expose] public section
noncomputable section
namespace EoS.Delay

private theorem s_deriv (y : ℝ) : HasDerivAt s (1 + 2*y) y := by
  convert (((hasDerivAt_id y).const_add 2).add ((hasDerivAt_id y).pow 2)) using 1
  · rfl
  · simp

theorem step_eq (ε : ℝ) (p : Point) : step ε p =
    ⟨-(1 + p.y + p.y^2)*p.x, 0, p.y + ε - (1+2*p.y)*p.x^2/2, p.w+ε⟩ := by
  obtain ⟨x,r,y,w⟩ := p
  have dx := (((((hasDerivAt_id x).pow 2).const_mul (s y)).add_const (r^2)).div_const 2).sub_const (ε*(y+w))
  have dr := ((((hasDerivAt_id r).pow 2).const_add (s y * x^2)).div_const 2).sub_const (ε*(y+w))
  have dy := ((((s_deriv y).mul_const (x^2)).add_const (r^2)).div_const 2).sub
    (((hasDerivAt_id y).add_const w).const_mul ε)
  have dw := (((hasDerivAt_id w).const_add y).const_mul ε).const_sub ((s y*x^2+r^2)/2)
  change HasDerivAt (fun v => loss ε v r y w) _ x at dx
  change HasDerivAt (fun v => loss ε x v y w) _ r at dr
  change HasDerivAt (fun v => loss ε x r v w) _ y at dy
  change HasDerivAt (fun v => loss ε x r y v) _ w at dw
  have ey : deriv (fun v => loss ε x r v w) y = (1+2*y)*x^2/2 - ε := by rw [dy.deriv]; simp
  have ex : deriv (fun v => loss ε v r y w) x = s y*x := by rw [dx.deriv]; simp; ring
  have er : deriv (fun v => loss ε x v y w) r = r := by rw [dr.deriv]; simp
  have ew : deriv (fun v => loss ε x r y v) w = -ε := by rw [dw.deriv]; simp
  simp [step, ex, er, ey, ew, s]
  constructor <;> ring

private def q (y : ℝ) := 1+y+y^2

private theorem q_pos (y : ℝ) : 0 < q y := by
  unfold q
  nlinarith [sq_nonneg (y + 1/2)]

private theorem upper_fast {y : ℝ} (hl : -(1/4) ≤ y) (hu : y ≤ -(1/8)) : q y ≤ 9/10 := by
  unfold q
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (show y+1/8 ≤ 0 by linarith)
    (show 1+y-1/8 ≥ 0 by linarith)]

private theorem upper_slow {y : ℝ} (hl : -(1/4) ≤ y) (hu : y ≤ 1/32) : q y ≤ 21/20 := by
  unfold q
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (show y-1/32 ≤ 0 by linarith)
    (show 1+y+1/32 ≥ 0 by linarith)]

private def factor (N k : ℕ) : ℝ := (9/10:ℝ)^(min k (8*N)) * (21/20:ℝ)^(k-8*N)

private theorem factor_le_one {N k : ℕ} (hk : k ≤ 18*N) : factor N k ≤ 1 := by
  by_cases h : k ≤ 8*N
  · simp [factor, min_eq_left h, Nat.sub_eq_zero_of_le h, pow_le_one₀ (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num : (9:ℝ)/10 ≤ 1)]
  · have hd : k - 8*N ≤ 10*N := by omega
    calc
      factor N k ≤ (9 / 10 : ℝ)^(8*N) * (21 / 20 : ℝ)^(10*N) := by
        unfold factor
        rw [min_eq_right (by omega : 8*N ≤ k)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hd) (by positivity)
      _ = ((9/10 : ℝ)^8*(21/20 : ℝ)^10)^N := by rw [pow_mul, pow_mul, mul_pow]
      _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)

private theorem factor_step (N k : ℕ) : factor N (k+1) =
    (if k < 8*N then (9/10:ℝ) else 21/20) * factor N k := by
  by_cases h : k < 8*N
  · simp [factor, h, min_eq_left (by omega : k ≤ 8*N),
      Nat.sub_eq_zero_of_le (by omega : k ≤ 8*N), Nat.sub_eq_zero_of_le (by omega : k+1 ≤ 8*N), pow_succ]
    ring
  · have he : k+1-8*N = (k-8*N)+1 := by omega
    simp [factor, h, min_eq_right (by omega : 8*N ≤ k), min_eq_right (by omega : 8*N ≤ k+1), he, pow_succ]
    ring

/-- The subcritical decay pays for the later expansion up to step 18 N. -/
private theorem bootstrap {N : ℕ} (hN : 0 < N) (k : ℕ) (hk : k ≤ 18*N) :
  |(orbit N k).x| ≤ factor N k * (Real.sqrt (εN N)/8) ∧
  -(1/4)+(k:ℝ)*(εN N)*(63/64) ≤ (orbit N k).y ∧
  (orbit N k).y ≤ -(1/4)+(k:ℝ)*(εN N) := by
  have hnr : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : 0 < εN N := by unfold εN; positivity
  have hnorm : (64*(N:ℝ))*εN N=1 := by unfold εN; field_simp
  induction k with
  | zero => simp [orbit, factor, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (εN N)/8)]
  | succ k ih =>
    obtain ⟨hx,hl,hu⟩ := ih (by omega)
    have hl' : -(1/4) ≤ (orbit N k).y := by
      have : 0 ≤ (k:ℝ)*(εN N)*(63/64) := by positivity
      linarith
    have bound (m : ℕ) (hkm : k ≤ m*N) : (k:ℝ)*εN N ≤ (m:ℝ)/64 := by
      have hkm' : (k:ℝ) ≤ (m:ℝ)*N := by exact_mod_cast hkm
      calc
        (k:ℝ)*εN N ≤ ((m:ℝ)*N)*εN N := mul_le_mul_of_nonneg_right hkm' he.le
        _ = (m:ℝ)/64 := by linear_combination ((m:ℝ)/64) * hnorm
    have hu' : (orbit N k).y ≤ 1/32 := by linarith [bound 18 (by omega)]
    have hx' : |(orbit N k).x| ≤ Real.sqrt (εN N)/8 :=
      hx.trans (mul_le_of_le_one_left (by positivity) (factor_le_one (by omega)))
    have hsq : (orbit N k).x^2 ≤ εN N/64 := by
      have hh := sq_le_sq' (by linarith [neg_abs_le (orbit N k).x] : -(Real.sqrt (εN N)/8) ≤ (orbit N k).x) ((le_abs_self _).trans hx')
      nlinarith [Real.sq_sqrt he.le]
    have hfeedback : 0 ≤ (1+2*(orbit N k).y)*(orbit N k).x^2/2 := by
      exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num)
    have hsmall : (1+2*(orbit N k).y)*(orbit N k).x^2/2 ≤ εN N/64 := by
      nlinarith [mul_nonneg (show 0 ≤ 1-2*(orbit N k).y by linarith) (sq_nonneg (orbit N k).x)]
    rw [orbit, step_eq]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · have hp := q_pos (orbit N k).y
      change |-(q (orbit N k).y) * (orbit N k).x| ≤ _
      rw [abs_mul, abs_neg, abs_of_pos hp, factor_step, mul_assoc]
      apply mul_le_mul _ hx (abs_nonneg _) _
      · split_ifs with h
        · apply upper_fast hl'; linarith [bound 8 (by omega)]
        · exact upper_slow hl' hu'
      · split_ifs <;> norm_num
    · push_cast; linarith
    · push_cast; linarith

private theorem never_zero (N : ℕ) (hn : 0 < N) (k : ℕ) : (orbit N k).x ≠ 0 := by
  induction k with
  | zero => change Real.sqrt (εN N) / 8 ≠ 0; unfold εN; positivity
  | succ k ih =>
    rw [orbit, step_eq]
    exact mul_ne_zero (neg_ne_zero.mpr (q_pos _).ne') ih

private theorem tangent (N k : ℕ) : (orbit N k).w = (k:ℝ)* εN N := by
  induction k with
  | zero => simp [orbit]
  | succ k ih => rw [orbit,step_eq]; dsimp; rw [ih]; push_cast; ring

theorem delay_lower_bound : DelayStatement := by
  intro N hn
  refine ⟨never_zero N hn, ?_⟩
  intro k hlo hup
  refine ⟨?_, tangent N k⟩
  obtain ⟨_, hy, _⟩ := bootstrap hn k hup
  have hnr : 0 < (N:ℝ) := by exact_mod_cast hn
  have hε : 0 < εN N := by unfold εN; positivity
  have hkn : (17:ℝ)*N ≤ (k:ℝ) := by exact_mod_cast hlo
  have htime : 17/64 ≤ (k:ℝ)*εN N := by
    calc
      17/64 = ((17:ℝ)*N)*εN N := by unfold εN; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hkn hε.le
  rw [projectedY, min_eq_right (by linarith)]
  linarith

#print axioms delay_lower_bound
end EoS.Delay

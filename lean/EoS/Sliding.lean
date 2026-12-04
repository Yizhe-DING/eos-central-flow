module

public import EoS.SlidingGeometry
public import EoS.SlidingEnergy

@[expose] public section
noncomputable section
namespace EoS.Sliding

/-- Sum the tangential drift error using the uniform normal displacement. -/
private theorem tangent_error {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (R Z : ℕ → ℝ) (hz0 : Z 0 = 0)
    (hz : ∀ k, Z (k+1)=Z k+ε*(1+R k))
    (hb : ∀ k : ℕ, (k:ℝ)*ε ≤ 1/1000 → |R k| ≤ 3*δ)
    (k : ℕ) (hk : (k:ℝ)*ε ≤ 1/1000) :
    |Z k-(k:ℝ)*ε| ≤ (3/1000)*δ := by
  have local_bound (n : ℕ) (cap : (n:ℝ)*ε ≤ 1/1000) :
      |Z n-(n:ℝ)*ε| ≤ (n:ℝ)*ε*(3*δ) := by
    induction n with
    | zero => simp [hz0]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at cap
      have prev : (n:ℝ)*ε ≤ 1/1000 := by linarith
      have e : Z (n+1)-((n+1:ℕ):ℝ)*ε = (Z n-(n:ℝ)*ε) + ε*R n := by
        rw [hz, Nat.cast_succ]; ring
      rw [e]
      calc
        _ ≤ |Z n-(n:ℝ)*ε| + |ε * R n| := abs_add_le _ _
        _ ≤ (n:ℝ)*ε*(3*δ) + ε*(3*δ) := by
          rw [abs_mul, abs_of_pos he]
          exact add_le_add (ih prev) (mul_le_mul_of_nonneg_left (hb n prev) he.le)
        _ = _ := by push_cast; ring
  nlinarith [local_bound k hk, mul_le_mul_of_nonneg_right hk (show 0 ≤ 3*δ by positivity)]

/-- The endpoint normal displacement, divided by the window length, is the
    only boundary term in the covariance estimate. -/
private theorem covariance_window {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) (hde : δ^2=ε)
    (R Z Q : ℕ → ℝ) (hQ : ∀ i, 0 ≤ Q i)
    (hr : ∀ i, R (i+1)=R i+ε*(1+Z i-Q i/2-R i*Q i))
    (hb : ∀ i : ℕ, (i:ℝ)*ε ≤ 1/1000 →
      |R i| ≤ 3*δ ∧ |Z i-(i:ℝ)*ε| ≤ (3/1000)*δ ∧ Q i ≤ 24)
    (k L : ℕ) (hL : 0<L) (cap : ((k:ℝ)+(L:ℝ))*ε ≤ 1/1000) :
    |(∑ j ∈ Finset.range L, Q (k+j))/(L:ℝ) - 2*(1+(k:ℝ)*ε)| ≤
      150*δ + 12/((L:ℝ)*δ) + 4*(L:ℝ)*ε := by
  let B := 2*(1+(k:ℝ)*ε)
  let err (j : ℕ) := 2*(Z (k+j)-(k:ℝ)*ε)-2*R (k+j)*Q (k+j)
  let C := 150*δ+4*(L:ℝ)*ε
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  have hcap (j : ℕ) (hle : j ≤ L) : ((k+j:ℕ):ℝ)*ε ≤ 1/1000 := by
    push_cast
    have hj : (j:ℝ) ≤ L := by exact_mod_cast hle
    exact (mul_le_mul_of_nonneg_right (by linarith) he.le).trans cap
  have per (j : ℕ) : Q (k+j)-B + 2*(R (k+j+1)-R (k+j))/ε = err j := by
    rw [hr (k+j)]
    dsimp [B,err]
    field_simp
    ring
  have telescoping (m : ℕ) :
      (∑ j ∈ Finset.range m, Q (k+j))-(m:ℝ)*B + 2*(R (k+m)-R k)/ε =
        ∑ j ∈ Finset.range m, err j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
      linear_combination ih + per m
  have herr (j : ℕ) (hle : j ≤ L) : |err j| ≤ C := by
    obtain ⟨rb,zb,qb⟩ := hb (k+j) (hcap j hle)
    have hj : (j:ℝ) ≤ (L:ℝ) := by exact_mod_cast hle
    have hje := mul_le_mul_of_nonneg_right hj he.le
    have hjpos : 0 ≤ (j:ℝ)*ε := by positivity
    have prod : |R (k+j)*Q (k+j)| ≤ 3*δ*24 := by
      rw [abs_mul, abs_of_nonneg (hQ _)]
      exact mul_le_mul rb qb (hQ _) (by positivity)
    have zlo := (abs_le.mp zb).1
    have zhi := (abs_le.mp zb).2
    push_cast at zlo zhi
    dsimp [err,C]
    apply abs_le.mpr
    constructor <;> nlinarith [(abs_le.mp prod).1, (abs_le.mp prod).2]
  have sum_err : |∑ j ∈ Finset.range L, err j| ≤ (L:ℝ)*C :=
    calc
      _ ≤ ∑ j ∈ Finset.range L, |err j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range L, C :=
        Finset.sum_le_sum (fun j hj => herr j (Finset.mem_range.mp hj).le)
      _ = _ := by simp
  have start := (hb k (by simpa using hcap 0 (Nat.zero_le L))).1
  have finish := (hb (k+L) (hcap L le_rfl)).1
  have displacement : |R (k+L)-R k| ≤ 6*δ := by
    obtain ⟨a,b⟩ := abs_le.mp start
    obtain ⟨c,d⟩ := abs_le.mp finish
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have boundary : |2*(R (k+L)-R k)/ε| ≤ 12/δ := by
    rw [abs_div, abs_mul, abs_of_pos he, abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_div_iff₀ he hd).2
    rw [← hde]
    nlinarith [mul_le_mul_of_nonneg_right displacement hd.le]
  let S := ∑ j ∈ Finset.range L, Q (k+j)
  have raw : |S-(L:ℝ)*B| ≤ (L:ℝ)*C+12/δ := by
    dsimp only [S]
    obtain ⟨elo,ehi⟩ := abs_le.mp sum_err
    obtain ⟨blo,bhi⟩ := abs_le.mp boundary
    apply abs_le.mpr
    constructor <;> linarith [telescoping L]
  change |S/(L:ℝ)-B| ≤ _
  rw [show S/(L:ℝ)-B = (S-(L:ℝ)*B)/(L:ℝ) by field_simp,
    abs_div, abs_of_pos hLr]
  calc
    _ ≤ ((L:ℝ)*C+12/δ)/(L:ℝ) := div_le_div_of_nonneg_right raw hLr.le
    _ = _ := by dsimp [C]; field_simp; ring

theorem active_sliding : SlidingStatement := by
  intro ε x₀ he hs h1 h3
  let δ := Real.sqrt ε
  let R (k : ℕ) := (orbit ε x₀ k).r
  let Z (k : ℕ) := (orbit ε x₀ k).z
  let Q := q ε x₀
  let u (k : ℕ) := R k/δ
  let b (k : ℕ) := 1+Z k
  have hd : 0<δ := Real.sqrt_pos.mpr he
  have hde : δ^2=ε := Real.sq_sqrt he.le
  have scaled (k) : δ*u k = R k := by dsimp [u]; field_simp
  have hx (k) : Q (k+1)=Q k*(1+R k+(R k)^2)^2 := (actual_recurrences he x₀ k).1
  have hr (k) : R (k+1)=R k+ε*(1+Z k-Q k/2-R k*Q k) := (actual_recurrences he x₀ k).2.1
  have hz (k) : Z (k+1)=Z k+ε*(1+R k) := (actual_recurrences he x₀ k).2.2
  have hu (k) : u (k+1)=u k+δ*(b k-Q k/2)-δ^2*u k*Q k := by
    change R (k+1)/δ = _
    rw [hr, ← hde]
    dsimp [u,b]
    field_simp
    ring
  have hq (k) : Q (k+1)=Q k*(1+(δ*u k+δ^2*(u k)^2))^2 := by
    rw [hx, ← mul_pow, scaled]; ring
  have hb (k) : b (k+1)=b k+δ^2*(1+δ*u k) := by
    dsimp only [b]; rw [hz, hde, scaled]; ring
  have u0 : u 0=0 := by change (0:ℝ)/δ=0; simp
  have b0 : b 0=1 := by change (1:ℝ)+0=1; ring
  have bounds := energy_bounds hd hs u Q b u0 h1 h3 b0 hu hq hb
  have rq (k : ℕ) (cap : (k:ℝ)*ε≤1/1000) : |R k|≤3*δ ∧ Q k≤24 := by
    obtain ⟨ub,qb,_⟩ := bounds k (by simpa [hde] using cap)
    rw [← scaled,abs_mul,abs_of_pos hd]
    refine ⟨?_,qb⟩
    nlinarith [mul_le_mul_of_nonneg_left ub hd.le]
  have all_bounds (k : ℕ) (cap : (k:ℝ)*ε≤1/1000) :
      |R k|≤3*δ ∧ |Z k-(k:ℝ)*ε|≤(3/1000)*δ ∧ Q k≤24 :=
    ⟨(rq k cap).1, tangent_error he hd R Z rfl hz (fun i hi => (rq i hi).1) k cap, (rq k cap).2⟩
  refine ⟨all_bounds, ?_⟩
  have Qpos (k) : 0 ≤ Q k := by dsimp [Q,q]; positivity
  exact covariance_window he hd hde R Z Q Qpos hr all_bounds

/-- The raw hypotheses, full reference trajectory and a positive window can
    be realized simultaneously at a concrete, nonstationary initial state. -/
theorem active_sliding_example :
    let ε : ℝ := 1/65536
    let x₀ : ℝ := 1/256
    0 < ε ∧ Real.sqrt ε ≤ 1/16 ∧ 1 ≤ x₀^2/ε ∧ x₀^2/ε ≤ 3 ∧
    |(orbit ε x₀ 32).z - 32*ε| ≤ (3/1000)*Real.sqrt ε ∧
    |(∑ j ∈ Finset.range 16, q ε x₀ (16+j))/16 - 2*(1+16*ε)| ≤
      150*Real.sqrt ε + 12/(16*Real.sqrt ε) + 4*16*ε := by
  let ε : ℝ := 1/65536
  let x₀ : ℝ := 1/256
  have he : 0<ε := by norm_num [ε]
  have hs : Real.sqrt ε ≤ 1/16 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num [ε]⟩
  have h1 : 1≤x₀^2/ε := by norm_num [ε,x₀]
  have h3 : x₀^2/ε≤3 := by norm_num [ε,x₀]
  have result := active_sliding ε x₀ he hs h1 h3
  exact ⟨he,hs,h1,h3,(result.1 32 (by norm_num [ε])).2.1,
    result.2 16 16 (by decide) (by norm_num [ε])⟩

/-- On the explicit family ε=N⁻⁴ a window N³ has width 1/N in slow time. -/
def window_error (N k : ℕ) (x₀ : ℝ) : ℝ :=
  let ε := 1/(N:ℝ)^4
  |(∑ j ∈ Finset.range (N^3), q ε x₀ (k+j))/((N:ℝ)^3) - 2*(1+(k:ℝ)*ε)|

theorem power_window_bound {N k : ℕ} (hN : 4 ≤ N) (x₀ : ℝ)
    (h1 : 1 ≤ x₀^2/(1/(N:ℝ)^4)) (h3 : x₀^2/(1/(N:ℝ)^4) ≤ 3)
    (cap : ((k:ℝ)+(N:ℝ)^3)*(1/(N:ℝ)^4) ≤ 1/1000) :
    window_error N k x₀ ≤ 150/(N:ℝ)^2 + 16/(N:ℝ) := by
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have he : (0:ℝ) < 1/(N:ℝ)^4 := by positivity
  have hs : Real.sqrt (1/(N:ℝ)^4) = 1/(N:ℝ)^2 := by
    rw [show (1/(N:ℝ)^4) = (1/(N:ℝ)^2)^2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hs16 : Real.sqrt (1/(N:ℝ)^4) ≤ 1/16 := by
    rw [hs]
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<16)).2
    nlinarith [sq_nonneg ((N:ℝ)-4)]
  have hL : 0 < N^3 := pow_pos (by omega) _
  have bound := (active_sliding (1/(N:ℝ)^4) x₀ he hs16 h1 h3).2 k (N^3) hL (by simpa using cap)
  rw [hs] at bound
  push_cast at bound
  change |(∑ j ∈ Finset.range (N^3), q _ _ (k+j))/((N:ℝ)^3)-_| ≤ _
  exact bound.trans_eq (by field_simp; ring)

open Filter Topology

/-- Every admissible sequence of window starts and natural-scale initial
    amplitudes has vanishing local covariance error along this family. -/
theorem power_window_converges (k : ℕ → ℕ) (x₀ : ℕ → ℝ)
    (hdata : ∀ᶠ n : ℕ in atTop,
      1 ≤ (x₀ n)^2/(1/(n:ℝ)^4) ∧ (x₀ n)^2/(1/(n:ℝ)^4) ≤ 3 ∧
      (((k n:ℕ):ℝ)+(n:ℝ)^3)*(1/(n:ℝ)^4) ≤ 1/1000) :
    Tendsto (fun n => window_error n (k n) (x₀ n)) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have rate : Tendsto (fun n : ℕ => 150/(n:ℝ)^2 + 16/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((hi.pow 2).const_mul 150).add (hi.const_mul 16)
  apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _ rate
  filter_upwards [hdata,eventually_ge_atTop (4:ℕ)] with n hn hn4
  exact power_window_bound hn4 _ hn.1 hn.2.1 hn.2.2

/-- The sequence beginning at the sliding boundary with x₀=N⁻² satisfies
    the hypotheses at every N ≥ 1000. -/
theorem power_window_example :
    Tendsto (fun n : ℕ => window_error n 0 (1/(n:ℝ)^2)) atTop (𝓝 0) := by
  apply power_window_converges (fun _ => 0)
  filter_upwards [eventually_ge_atTop (1000:ℕ)] with n hn
  have hnr : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ)<n := by linarith
  have ident : (1/(n:ℝ)^2)^2/(1/(n:ℝ)^4)=1 := by field_simp
  refine ⟨ident.ge, ident.le.trans (by norm_num), ?_⟩
  simp only [Nat.cast_zero, zero_add]
  rw [show (n:ℝ)^3*(1/(n:ℝ)^4) = 1/n by field_simp]
  exact (div_le_div_iff₀ hp (by norm_num : (0:ℝ)<1000)).2 (by linarith)

#print axioms active_sliding
#print axioms active_sliding_example
#print axioms power_window_bound
#print axioms power_window_converges
#print axioms power_window_example
end EoS.Sliding

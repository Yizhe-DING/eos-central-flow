module

public import EoS.SeedR2Statements
public import EoS.Recovery

@[expose] public section
noncomputable section
namespace EoS.Seed

private theorem log_approx {y : ℝ} (hy : 0 ≤ y) :
    y-2*y^2 ≤ Real.log (1+y+y^2) ∧ Real.log (1+y+y^2) ≤ y+y^2 := by
  have p : 0 < 1+y+y^2 := by positivity
  have fourth : 0 ≤ y^4 := by positivity
  have cube : 0 ≤ y^3 := by positivity
  have inv : 1/(1+y+y^2) ≤ 1-y+2*y^2 := (div_le_iff₀ p).2 (by nlinarith [sq_nonneg y])
  have low := Real.one_sub_inv_le_log_of_pos p
  rw [inv_eq_one_div] at low
  exact ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos p]⟩

/-- While the amplitude is below its recovery threshold the cumulative slow
feedback is bounded by the growth of its square. The penultimate estimate
controls the endpoint correction and the last two estimates control the
integrated logarithmic gain. -/
private theorem before_recovery {ε : ℝ} {a y : ℕ → ℝ} (ep : 0 < ε)
    (apos : ∀ j, 0 < a j) (y0 : y 0 = 0)
    (ax : ∀ j, a (j+1) = (1+y j+(y j)^2)*a j)
    (yy : ∀ j, y (j+1) = y j + ε - (1+2*y j)*(a j)^2/2)
    (k : ℕ) (cap : ε*(k:ℝ) ≤ 1/4) (pre : ∀ j < k, (a j)^2 ≤ ε/4) :
    let t := (k:ℝ)
    let d := ε*t-y k
    let gain := Real.log (a k)-Real.log (a 0)
    0 ≤ d ∧ y k ≥ ε*t/2 ∧ d ≤ t*(a k)^2 ∧
    (t-1)*d ≤ 2*(a k)^2/ε ∧
    ε*t*(t-1)/2 - (a k)^2/ε - 2*ε^2*t^3 ≤ gain ∧
    gain ≤ ε*t*(t-1)/2 + ε^2*t^3 := by
  induction k with
  | zero =>
    simp [y0]
    constructor <;> positivity
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one] at cap
    obtain ⟨dpos,yl,dcap,endpoint,glo,ghi⟩ :=
      ih (by linarith) (fun j hj => pre j (by omega))
    dsimp only at dpos yl dcap endpoint glo ghi ⊢
    let t := (k:ℝ)
    let d := ε*t-y k
    have tpos : 0 ≤ t := by positivity
    have etpos : 0 ≤ ε*t := mul_nonneg ep.le tpos
    have yp : 0 ≤ y k := by dsimp [t] at *; linarith
    have yu : y k ≤ ε*t := by linarith
    have ycap : y k ≤ 1/4 := by dsimp [t] at *; linarith
    have amax := pre k (by omega)
    have coeff : 0 ≤ (1+2*y k)/2 := by linarith
    have coeff' : (1+2*y k)/2 ≤ 1 := by linarith
    let f := (1+2*y k)*(a k)^2/2
    have fp : 0 ≤ f := by dsimp [f]; positivity
    have fs : f ≤ (a k)^2 := by
      dsimp [f]; linarith [mul_le_mul_of_nonneg_right coeff' (sq_nonneg (a k))]
    have fe : f ≤ ε/2 := by linarith
    have yroll : y (k+1) = y k + ε - f := yy k
    have mpos : 0 < 1+y k+(y k)^2 := by positivity
    have mon : a k ≤ a (k+1) := by
      rw [ax]; nlinarith [mul_nonneg yp (apos k).le, mul_nonneg (sq_nonneg (y k)) (apos k).le]
    have monsq := (sq_le_sq₀ (apos k).le (apos (k+1)).le).mpr mon
    have faster : ε*t*(a k)^2 ≤ (a (k+1))^2-(a k)^2 := by
      have ql : 2*y k ≤ (1+y k+(y k)^2)^2-1 := by
        nlinarith [sq_nonneg (y k), sq_nonneg ((y k)^2), mul_nonneg yp (sq_nonneg (y k))]
      have p := mul_le_mul_of_nonneg_right ql (sq_nonneg (a k))
      have l := mul_le_mul_of_nonneg_right (show ε*t ≤ 2*y k by linarith) (sq_nonneg (a k))
      rw [ax, mul_pow]
      nlinarith only [p,l]
    have incr : t*(a k)^2 ≤ (a (k+1))^2/ε-(a k)^2/ε := by
      rw [← sub_div]; apply (le_div_iff₀ ep).2; linarith only [faster]
    obtain ⟨lglo,lghi⟩ := log_approx yp
    have logs : Real.log (a (k+1)) = Real.log (1+y k+(y k)^2)+Real.log (a k) := by
      rw [ax, Real.log_mul mpos.ne' (apos k).ne']
    have ys : (y k)^2 ≤ (ε*t)^2 := (sq_le_sq₀ yp etpos).mpr yu
    have ets : 0 ≤ ε^2*t := by positivity
    have ets2 : 0 ≤ ε^2*t^2 := by positivity
    change 0 ≤ ε*(↑(k+1):ℝ)-y (k+1) ∧ _
    rw [Nat.cast_succ, yroll, logs]
    change 0 ≤ ε*(t+1)-(y k+ε-f) ∧ _
    refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩
    · nlinarith only [dcap,fs,monsq,mul_le_mul_of_nonneg_left monsq tpos]
    · have tf := mul_le_mul_of_nonneg_left fs tpos
      simp only [div_eq_mul_inv] at endpoint incr ⊢
      dsimp only [t] at tf incr
      nlinarith only [endpoint, dcap, tf, incr]
    · nlinarith only [glo,lglo,ys,dcap,incr,ets,ets2,sq_nonneg ε]
    · nlinarith only [ghi,lghi,ys,yu,ets,ets2,sq_nonneg ε]

theorem sharp_recovery : SharpRecoveryStatement := by
  intro ε x₀ ep hx
  let A := Real.sqrt ε/2
  let D := Real.log (A/|x₀|)
  let z := EoS.Delay.thresholdOrbit ε x₀
  let a := fun k => |(z k).x|
  let y := fun k => (z k).y
  change 1 ≤ D → ε*D ≤ 1/1024 → _
  intro hD hs
  obtain ⟨K,first,hit,Kl,Ku,_,_,_,_⟩ := EoS.Delay.recovery_bounds ε x₀ ep hx hD hs
  change (∀ i<K, a i<A) at first
  change A ≤ a K at hit
  change Real.sqrt (D/ε) ≤ K at Kl
  change (K:ℝ) ≤ 5*Real.sqrt (D/ε) at Ku
  have Ap : 0<A := by dsimp [A]; positivity
  have Asq : A^2=ε/4 := by dsimp [A]; rw [div_pow, Real.sq_sqrt ep.le]; ring
  have a0 : a 0 = |x₀| := rfl
  have y0 : y 0 = 0 := rfl
  have mp (j : ℕ) : 0 < 1+y j+(y j)^2 := by nlinarith [sq_nonneg (y j+1/2)]
  have ax (j : ℕ) : a (j+1) = (1+y j+(y j)^2)*a j := by
    change |(EoS.Delay.step ε _).x| = _
    rw [EoS.Delay.step_eq]; dsimp only; rw [abs_mul, abs_neg, abs_of_pos (mp j)]
  have yy (j : ℕ) : y (j+1) = y j + ε - (1+2*y j)*(a j)^2/2 := by
    change (EoS.Delay.step ε _).y = _; rw [EoS.Delay.step_eq]; simp [y,a,z]
  have apos (j : ℕ) : 0 < a j := by
    induction j with
    | zero => rw [a0]; exact abs_pos.mpr hx
    | succ k ih => rw [ax]; exact mul_pos (mp k) ih
  have Dpos : 0 < D := by linarith
  let T := (K:ℝ)
  let W := Real.sqrt (ε*D)
  have ws : W^2 = ε*D := Real.sq_sqrt (mul_nonneg ep.le Dpos.le)
  have wp : 0 ≤ W := Real.sqrt_nonneg _
  have wlim : W ≤ 1/32 := by apply le_of_sq_le_sq _ (by norm_num); nlinarith only [hs,ws]
  have Rpos : 0 ≤ Real.sqrt (D/ε) := Real.sqrt_nonneg _
  have rs : (Real.sqrt (D/ε))^2 = D/ε := Real.sq_sqrt (div_nonneg Dpos.le ep.le)
  have rs' : ε*(Real.sqrt (D/ε))^2 = D := by rw [rs]; field_simp
  have er : ε*Real.sqrt (D/ε) = W := by
    apply (sq_eq_sq₀ (mul_nonneg ep.le Rpos) wp).mp
    rw [mul_pow,ws]; linear_combination ε * rs'
  have et : ε*T ≤ 5*W := by
    have p := mul_le_mul_of_nonneg_left Ku ep.le
    dsimp only [T]
    linarith only [p,er]
  have cap : ε*T ≤ 1/4 := by linarith
  have tp : 0 ≤ T := by positivity
  have Dk : D ≤ ε*T^2 := by
    have t := (sq_le_sq₀ Rpos tp).mpr Kl
    linarith only [mul_le_mul_of_nonneg_left t ep.le, rs']
  have Tbig : 2 ≤ T := by
    by_contra! h
    have up := mul_le_mul_of_nonneg_left h.le (mul_nonneg ep.le tp)
    nlinarith only [Dk,up,hD,cap]
  have tpos : 0<T := by linarith
  have Kpos : 0 < K := by dsimp only [T] at tpos; exact_mod_cast tpos
  have pre (i : ℕ) (hi : i<K) : (a i)^2 ≤ ε/4 := by
    rw [← Asq]; exact (sq_le_sq₀ (apos i).le Ap.le).mpr (first i hi).le
  have preK := before_recovery ep apos y0 ax yy K cap pre
  obtain ⟨dpos,_,_,ed,glo,ghi⟩ := preK
  have ecap : ε*(↑(K-1):ℝ) ≤ 1/4 := by
    have n : ((K-1:ℕ):ℝ) ≤ T := by dsimp only [T]; exact_mod_cast Nat.sub_le K 1
    linarith [mul_le_mul_of_nonneg_left n ep.le]
  have bef := before_recovery ep apos y0 ax yy (K-1) ecap (fun i hi => pre i (by omega))
  obtain ⟨dn,yl,_,_,_,_⟩ := bef
  have yn : 0 ≤ y (K-1) := by
    have : 0 ≤ ε*((K-1:ℕ):ℝ) := by positivity
    linarith
  have yu : y (K-1) ≤ 1/4 := by linarith
  have ms : 1+y (K-1)+(y (K-1))^2 ≤ 2 := by nlinarith [mul_nonneg yn (show 0 ≤ 1/4-y (K-1) by linarith)]
  have pred : (K-1)+1=K := by omega
  have ylast := ax (K-1)
  rw [pred] at ylast
  have endA : a K ≤ 2*A := by
    rw [ylast]; exact mul_le_mul ms (first (K-1) (by omega)).le (apos _).le (by norm_num)
  have endSq : (a K)^2/ε ≤ 1 := by
    apply (div_le_iff₀ ep).2
    nlinarith [(sq_le_sq₀ (apos K).le (by positivity)).mpr endA]
  have hlog : D=Real.log A - Real.log (a 0) := by
    rw [a0]; exact Real.log_div Ap.ne' (abs_pos.mpr hx).ne'
  have gMin : D ≤ Real.log (a K)-Real.log (a 0) := by linarith [Real.log_le_log Ap hit]
  have gMax : Real.log (a K)-Real.log (a 0) ≤ D+1 := by
    have lg := Real.log_le_log (apos K) endA
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) Ap.ne'] at lg
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have cub : ε^2*T^3 ≤ 125*D*W := by
    have cube := pow_le_pow_left₀ (mul_nonneg ep.le tp) et 3
    have w3 : W^3=ε*D*W := by rw [pow_succ,ws]
    apply (mul_le_mul_iff_right₀ ep).mp
    nlinarith only [cube,w3]
  refine ⟨K,first,hit,?_,?_⟩
  · change |ε*T^2/(2*D)-1| ≤ 3/D+250*W
    have pd : 0 < 2*D := by positivity
    rw [abs_le]
    have eq : 3/D*(2*D)=6 := by field_simp; norm_num
    constructor
    · have lb : -(3/D+250*W)+1 ≤ ε*T^2/(2*D) := by
        apply (le_div_iff₀ pd).mpr
        dsimp only [T] at cub ⊢
        nlinarith only [gMin,ghi,cub,eq,show 0≤ε*(K:ℝ) by positivity, Dpos,
          show 0≤D*W by positivity]
      linarith
    · have ub : ε*T^2/(2*D) ≤ 3/D+250*W+1 := by
        apply (div_le_iff₀ pd).mpr
        dsimp only [T] at cap cub ⊢
        nlinarith only [gMax,glo,cub,eq,endSq,cap,show 0 ≤ D*W by positivity]
      linarith
  · change |y K/(ε*T)-1| ≤ 4/D
    have etp : 0 < ε*T := by positivity
    have yu' : y K/(ε*T) ≤ 1 := (div_le_one etp).mpr (by linarith)
    rw [abs_of_nonpos (by linarith : y K/(ε*T)-1 ≤ 0)]
    have dnon : 0 ≤ ε*T-y K := dpos
    have endp : (T-1)*(ε*T-y K) ≤ 2 := by
      have eq : 2*(a K)^2/ε = 2*((a K)^2/ε) := by ring
      rw [eq] at ed
      linarith
    have td : T*(ε*T-y K) ≤ 4 := by
      have diff := mul_nonneg (show 0≤T-2 by linarith) dnon
      nlinarith only [diff,endp]
    have p := mul_le_mul_of_nonneg_right Dk dnon
    have b := mul_le_mul_of_nonneg_left td (mul_nonneg ep.le tp)
    have goalineq : (ε*T-y K)*D ≤ 4*(ε*T) := by nlinarith only [p,b]
    have eq : -(y K/(ε*T)-1) = (ε*T-y K)/(ε*T) := by
      rw [sub_div, div_self etp.ne']; ring
    rw [eq]
    exact (div_le_div_iff₀ etp Dpos).mpr goalineq

theorem sharp_recovery_witness :
    let ε : ℝ := 1/4096
    let x := (Real.sqrt ε/2)/Real.exp 1
    let D := Real.log ((Real.sqrt ε/2)/|x|)
    0 < ε ∧ x ≠ 0 ∧ 1 ≤ D ∧ ε*D ≤ 1/1024 := EoS.Delay.recovery_witness

example : type_of% sharp_recovery = SharpRecoveryStatement := rfl
#print axioms sharp_recovery
#print axioms sharp_recovery_witness
end EoS.Seed

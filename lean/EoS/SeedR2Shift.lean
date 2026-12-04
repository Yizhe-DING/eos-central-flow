module

public import EoS.SeedR2Statements

@[expose] public section
noncomputable section
namespace EoS.Seed

private theorem s_deriv (y : ℝ) : HasDerivAt EoS.Delay.s (1+2*y) y := by
  convert (((hasDerivAt_id y).const_add 2).add ((hasDerivAt_id y).pow 2)) using 1
  · rfl
  · simp

private theorem hx (b x y : ℝ) :
    HasDerivAt (fun u => h b u y) (-(b*EoS.Delay.s y)) x := by
  simpa [h] using (((hasDerivAt_id x).const_mul (b*EoS.Delay.s y)).const_sub (-y))

private theorem step_eq (b ε x y : ℝ) : step b ε (x,y) =
    (ε*b - (1+y+y^2)*(x-ε*b),
     y+ε - (1+2*y)*((x-ε*b)^2-ε^2*b^2)/2) := by
  have dx := ((((hasDerivAt_id x).pow 2).const_mul (EoS.Delay.s y)).div_const 2).add
    ((hx b x y).const_mul ε)
  have hy := (hasDerivAt_id y).neg.sub (((s_deriv y).const_mul b).mul_const x)
  have dy := (((s_deriv y).mul_const (x^2)).div_const 2).add (hy.const_mul ε)
  change HasDerivAt (fun u => loss b ε u y) _ x at dx
  change HasDerivAt (fun u => loss b ε x u) _ y at dy
  simp only [step, dx.deriv, dy.deriv, EoS.Delay.s, id_eq]
  apply Prod.ext <;> dsimp <;> ring

private def decay (N k : ℕ) : ℝ :=
  (9/10:ℝ)^(min k (8*N)) * (21/20:ℝ)^(k-8*N)

private theorem decay_tail {N k : ℕ} (hl : 8*N ≤ k) (hu : k ≤ 18*N) :
    decay N k ≤ (3/4:ℝ)^N := by
  calc
    decay N k ≤ (9/10:ℝ)^(8*N) * (21/20:ℝ)^(10*N) := by
      unfold decay
      rw [min_eq_right hl]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = ((9/10:ℝ)^8*(21/20:ℝ)^10)^N := by rw [pow_mul, pow_mul, mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) N

private theorem decay_le_one {N k : ℕ} (hu : k ≤ 18*N) : decay N k ≤ 1 := by
  by_cases h : k ≤ 8*N
  · simp [decay, min_eq_left h, Nat.sub_eq_zero_of_le h,
      pow_le_one₀ (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num : (9:ℝ)/10 ≤ 1)]
  · exact (decay_tail (by omega) hu).trans (pow_le_one₀ (by norm_num) (by norm_num))

private theorem decay_step (N k : ℕ) : decay N (k+1) =
    (if k < 8*N then (9/10:ℝ) else 21/20) * decay N k := by
  by_cases h : k < 8*N
  · simp [decay, h, min_eq_left (by omega : k ≤ 8*N),
      Nat.sub_eq_zero_of_le (by omega : k ≤ 8*N), Nat.sub_eq_zero_of_le (by omega : k+1 ≤ 8*N), pow_succ]
    ring
  · have he : k+1-8*N = (k-8*N)+1 := by omega
    simp [decay, h, min_eq_right (by omega : 8*N ≤ k), min_eq_right (by omega : 8*N ≤ k+1), he, pow_succ]
    ring

private theorem pos_eps {N : ℕ} (hn : 64 ≤ N) : 0 < EoS.Delay.εN N := by
  have hnr : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  unfold EoS.Delay.εN
  positivity

private theorem time_eq {N : ℕ} (hn : 64 ≤ N) (m : ℕ) :
    ((m*N:ℕ):ℝ)*EoS.Delay.εN N = (m:ℝ)/64 := by
  have hnr : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  unfold EoS.Delay.εN
  push_cast
  field_simp

private theorem eps_small {N : ℕ} (hn : 64 ≤ N) : EoS.Delay.εN N ≤ 1/4096 := by
  have hnr : 64 ≤ (N:ℝ) := by exact_mod_cast hn
  unfold EoS.Delay.εN
  apply (div_le_iff₀ (by positivity)).2
  linarith

private theorem multiplier_pos (y : ℝ) : 0 < 1+y+y^2 := by nlinarith [sq_nonneg (y+1/2)]

/-- The subcritical contraction dominates amplification up to 18N, with room
for the O(ε²) change in slow drift produced by translating the valley. -/
private theorem bootstrap {N : ℕ} {b v : ℝ} (hn : 64 ≤ N) (hb : 1 ≤ b) (hb' : b ≤ 2)
    (hv : |v| ≤ Real.sqrt (EoS.Delay.εN N)/8) (k : ℕ) (hk : k ≤ 18*N) :
    let ε := EoS.Delay.εN N
    let z := orbit b ε v
    |(z k).1 - ε*b| ≤ decay N k * (Real.sqrt ε/8) ∧
    -(1/4)+(k:ℝ)*ε*(63/64) ≤ (z k).2 ∧ (z k).2 ≤ -(1/4)+(k:ℝ)*ε*(65/64) := by
  let ε := EoS.Delay.εN N
  let z := orbit b ε v
  let r := fun j => (z j).1 - ε*b
  let y := fun j => (z j).2
  have ep : 0 < ε := pos_eps hn
  have es : ε ≤ 1/4096 := eps_small hn
  have roll (j : ℕ) : z (j+1) = step b ε ((z j).1,(z j).2) := rfl
  have recx (j : ℕ) : r (j+1) = -(1+y j+(y j)^2)*r j := by
    dsimp only [r,y]; rw [roll,step_eq]; dsimp; ring
  have recy (j : ℕ) : y (j+1) = y j + ε - (1+2*y j)*((r j)^2-ε^2*b^2)/2 := by
    dsimp only [r,y]; rw [roll,step_eq]
  have tm {j m : ℕ} (hj : j ≤ m*N) : (j:ℝ)*ε ≤ (m:ℝ)/64 := by
    rw [← time_eq hn m]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) ep.le
  change |r k| ≤ _ ∧ _ ≤ y k ∧ y k ≤ _
  induction k with
  | zero => simpa [r,y,z,orbit,decay] using hv
  | succ k ih =>
    obtain ⟨hr,yl,yu⟩ := ih (by omega)
    have tpos : 0 ≤ (k:ℝ)*ε := by positivity
    have low : -(1/4) ≤ y k := by linarith
    have top : y k ≤ 1/24 := by linarith [tm (show k ≤ 18*N by omega)]
    have amax := hr.trans (mul_le_of_le_one_left (by positivity) (decay_le_one (by omega)))
    have ars : (r k)^2 ≤ ε/64 := by
      have hh := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr amax
      rw [sq_abs] at hh
      nlinarith [Real.sq_sqrt ep.le]
    have cb : 0 ≤ 1+2*y k := by linarith
    have cb' : 1+2*y k ≤ 2 := by linarith
    have bbound : ε^2 * b^2 ≤ ε/64 := by
      have bs : b^2 ≤ 4 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg (show b-2≤0 by linarith) (show 0≤b+2 by linarith)]
      calc
        ε^2*b^2 ≤ ε^2*4 := mul_le_mul_of_nonneg_left bs (sq_nonneg _)
        _ ≤ _ := by nlinarith [mul_nonneg ep.le (show 0 ≤ 1/4096-ε by linarith)]
    have fr := mul_le_mul_of_nonneg_left ars cb
    have fb := mul_le_mul_of_nonneg_left bbound cb
    have cp := mul_le_mul_of_nonneg_right cb' (show 0 ≤ ε/64 by positivity)
    have nr := mul_nonneg cb (sq_nonneg (r k))
    have nb := mul_nonneg cb (mul_nonneg (sq_nonneg ε) (sq_nonneg b))
    refine ⟨?_, ?_, ?_⟩
    · rw [recx, abs_mul, abs_neg, abs_of_pos (multiplier_pos _), decay_step, mul_assoc]
      apply mul_le_mul _ hr (abs_nonneg _) _
      · split_ifs with h
        · have yl' : y k ≤ -(3/25) := by linarith [tm (show k ≤ 8*N by omega)]
          nlinarith [mul_nonpos_of_nonpos_of_nonneg (show y k+3/25 ≤ 0 by linarith)
            (show 0 ≤ 1+y k-3/25 by linarith)]
        · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show y k-1/24 ≤ 0 by linarith)
            (show 0 ≤ 1+y k+1/24 by linarith)]
      · split_ifs <;> norm_num
    · rw [recy]; push_cast; dsimp only [ε] at *; linarith
    · rw [recy]; push_cast; dsimp only [ε] at *; linarith

private theorem geometric_seed {N : ℕ} (hn : 64 ≤ N) :
    (3/4:ℝ)^N * (Real.sqrt (EoS.Delay.εN N)/8) ≤ EoS.Delay.εN N/2 := by
  have hnr : (64:ℝ) ≤ N := by exact_mod_cast hn
  have np : 0 < (N:ℝ) := by linarith
  let ε := EoS.Delay.εN N
  have esq := Real.sq_sqrt (pos_eps hn).le
  have norm : (64*(N:ℝ))*ε=1 := by dsimp [ε,EoS.Delay.εN]; field_simp
  have lower : (2*(N:ℝ))^2*ε = (N:ℝ)/16 := by linear_combination ((N:ℝ)/16)*norm
  have rpos := Real.sqrt_nonneg ε
  have big : 1 ≤ (N:ℝ) * Real.sqrt ε := by
    apply le_of_sq_le_sq _ (by positivity)
    change (Real.sqrt ε)^2 = ε at esq
    rw [mul_pow, esq]; nlinarith only [lower,hnr]
  have bern := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/3) N
  have inv : ((3/4:ℝ)^N) * ((1+1/3:ℝ)^N) = 1 := by rw [← mul_pow]; norm_num
  have p := mul_le_mul_of_nonneg_left bern (show 0 ≤ (3/4:ℝ)^N by positivity)
  have q : (3/4:ℝ)^N * (N:ℝ) ≤ 3 := by nlinarith [show 0 ≤ (3/4:ℝ)^N by positivity]
  change _ ≤ ε/2
  have scale : (3/4:ℝ)^N ≤ 4 * Real.sqrt ε := by
    apply (mul_le_mul_iff_left₀ np).mp
    nlinarith
  have final := mul_le_mul_of_nonneg_right scale (show 0 ≤ Real.sqrt ε/8 by positivity)
  change (Real.sqrt ε)^2 = ε at esq
  nlinarith only [final, esq]

theorem shifted_delay : ShiftedDelayStatement := by
  intro b hb hb'
  refine ⟨?_, ?_, ?_⟩
  · rw [(hx b 0 0).deriv]; simp [EoS.Delay.s]; ring
  · intro ε y; rw [step_eq]; simp
  intro N hn v
  let ε := EoS.Delay.εN N
  let z := orbit b ε v
  change 0 < |v| → |v| ≤ Real.sqrt ε/8 → _
  intro hv hp
  have ep : 0 < ε := pos_eps hn
  have es : ε ≤ 1/4096 := eps_small hn
  have bound := bootstrap hn hb hb' hp
  have nz (k : ℕ) : (z k).1-ε*b ≠ 0 := by
    induction k with
    | zero => simpa [z,orbit] using abs_pos.mp hv
    | succ k ih =>
      change (step b ε ((z k).1,(z k).2)).1-ε*b ≠ 0
      rw [step_eq]
      dsimp only
      intro hzero
      apply mul_ne_zero (multiplier_pos (z k).2).ne' ih
      linarith
  have tail {k : ℕ} (hl : 8*N ≤ k) (hu : k ≤ 18*N) :
      |(z k).1-ε*b| ≤ (3/4:ℝ)^N*(Real.sqrt ε/8) :=
    (bound k hu).1.trans (mul_le_mul_of_nonneg_right (decay_tail hl hu) (by positivity))
  have late {k : ℕ} (hl : 17*N ≤ k) (hu : k ≤ 18*N) :
      1/128 ≤ (z k).2 ∧ 1/4 ≤ (k:ℝ)*ε := by
    have kt : (17:ℝ)/64 ≤ (k:ℝ)*ε := by
      have te : ((17*N:ℕ):ℝ)*ε = 17/64 := by simpa using time_eq hn 17
      rw [← te]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) ep.le
    have low := (bound k hu).2.1
    change -(1/4)+(k:ℝ)*ε*(63/64) ≤ (z k).2 at low
    constructor <;> linarith
  have crosses : ∃ k, 0 ≤ (z k).2 := ⟨17*N, by linarith [(late (k := 17*N) (by omega) (by omega)).1]⟩
  let j := Nat.find crosses
  have cj : 0 ≤ (z j).2 := Nat.find_spec crosses
  have ju : j ≤ 17*N := Nat.find_min' crosses (by linarith [(late (k := 17*N) (by omega) (by omega)).1])
  have jl : 8*N ≤ j := by
    by_contra! h
    have t : (j:ℝ)*ε ≤ 8/64 := by
      have te : ((8*N:ℕ):ℝ)*ε = 8/64 := by simpa using time_eq hn 8
      rw [← te]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) ep.le
    have up := (bound j (by omega)).2.2
    change (z j).2 ≤ -(1/4)+(j:ℝ)*ε*(65/64) at up
    linarith
  have small := (tail jl (by omega)).trans (geometric_seed hn)
  change |(z j).1-ε*b| ≤ ε/2 at small
  have xpos : ε/2 ≤ (z j).1 := by linarith [(abs_le.mp small).1, mul_le_mul_of_nonneg_left hb ep.le]
  have xmax : (z j).1 ≤ 5*ε/2 := by linarith [(abs_le.mp small).2, mul_le_mul_of_nonneg_left hb' ep.le]
  have xabs : |(z j).1| = (z j).1 := abs_of_pos (by linarith)
  have sqrtp : 0 < Real.sqrt ε := Real.sqrt_pos.2 ep
  have sqrtid := Real.sq_sqrt ep.le
  have sx : (z j).1 ≤ Real.sqrt ε := by
    apply le_of_sq_le_sq _ sqrtp.le
    have xmaxsq := (sq_le_sq₀ (by linarith : 0 ≤ (z j).1) (by positivity)).mpr xmax
    nlinarith [mul_nonneg ep.le (show 0 ≤ 1/4096-ε by linarith)]
  refine ⟨⟨j,jl,ju,fun i hi => lt_of_not_ge (Nat.find_min crosses hi),cj,?_,?_,?_,?_⟩,
    fun k hl hu => ⟨abs_pos.mpr (nz k),tail hl hu⟩, ?_⟩
  · rwa [xabs]
  · rwa [xabs]
  · rw [xabs]
    apply mul_nonneg ep.le (Real.log_nonneg ((one_le_div (by linarith)).2 sx))
  · rw [xabs]
    have hxp : 0 < (z j).1 := by linarith
    have lg := Real.log_le_sub_one_of_pos (div_pos sqrtp hxp)
    have r : ε*(Real.sqrt ε/(z j).1) ≤ 2*Real.sqrt ε := by
      rw [← mul_div_assoc]; apply (div_le_iff₀ hxp).mpr
      nlinarith [mul_le_mul_of_nonneg_right xpos sqrtp.le]
    linarith [mul_le_mul_of_nonneg_left lg ep.le]
  · intro k hl hu
    obtain ⟨yd,tt⟩ := late hl hu
    change 1/128 ≤ (z k).2 - min ((k:ℝ)*ε-1/4) 0
    rw [min_eq_right (by linarith),sub_zero]; exact yd

theorem shifted_witness :
    let ε := EoS.Delay.εN 64
    let v := Real.sqrt ε / 8
    1 ≤ (1:ℝ) ∧ (1:ℝ) ≤ 2 ∧ 64 ≤ (64:ℕ) ∧ 0 < |v| ∧ |v| ≤ Real.sqrt ε/8 := by
  dsimp only
  have p := pos_eps (N := 64) (by decide)
  rw [abs_of_pos (by positivity : 0 < Real.sqrt (EoS.Delay.εN 64)/8)]
  exact ⟨by norm_num, by norm_num, le_rfl, by positivity, le_rfl⟩

example : type_of% shifted_delay = ShiftedDelayStatement := rfl
#print axioms shifted_delay
#print axioms shifted_witness
end EoS.Seed

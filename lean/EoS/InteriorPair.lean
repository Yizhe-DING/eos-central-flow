module

public import EoS.OscillationEnergy

@[expose] public section

noncomputable section
namespace EoS.Confinement

/-- On the bounded energy range, one step is short and its direction outside
    the central velocity band determines the sign of the covariance increment. -/
private theorem increment_bounds {d q u : ℝ} (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hq : 0 < q) (hq' : q ≤ 8) (hu : |u| ≤ 2) :
    let z := d*u
    let m := 1+z+z^2
    let dq := q*m^2-q
    |dq| ≤ 1/4 ∧ |d*(1+2*z)*(1-q)| < 1 ∧
      (3/4 ≤ q → 1/2 ≤ u → d/8 ≤ dq) ∧
      (3/4 ≤ q → u ≤ -(1/2) → dq ≤ -d/8) := by
  let z := d*u
  let m := 1+z+z^2
  change |q*m^2-q| ≤ _ ∧ |d*(1+2*z)*(1-q)| < _ ∧ _
  have za : |z| ≤ 2*d := by simp only [z,abs_mul,abs_of_pos hd]; linarith [mul_le_mul_of_nonneg_left hu hd.le]
  obtain ⟨zl,zu⟩ := abs_le.mp za
  have zsq : z^2 ≤ d := by
    have hh := (sq_le_sq₀ (abs_nonneg z) (by positivity : 0 ≤ 2*d)).mpr za
    rw [sq_abs] at hh
    nlinarith only [hh, mul_nonneg hd.le (show 0 ≤ 1-4*d by linarith)]
  have ml : 0 ≤ m := by dsimp [m]; nlinarith [sq_nonneg z]
  have mu : m+1 ≤ 3 := by dsimp [m]; linarith
  have md : |m-1| ≤ 3*d := by apply abs_le.mpr; dsimp [m]; constructor <;> nlinarith [sq_nonneg z]
  have df : q*m^2-q = q*(m-1)*(m+1) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [df, abs_mul, abs_mul, abs_of_pos hq, abs_of_nonneg (by linarith : 0 ≤ m+1)]
    have first := mul_le_mul hq' md (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 8)
    have both := mul_le_mul first mu (by linarith : 0 ≤ m+1) (show 0 ≤ 8*(3*d) by positivity)
    linarith only [both, hd']
  · rw [abs_mul, abs_mul, abs_of_pos hd]
    have zf : |1+2*z| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have qf : |1-q| ≤ 7 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h := mul_le_mul (mul_le_mul_of_nonneg_left zf hd.le) qf (abs_nonneg _) (by positivity : 0 ≤ d*2)
    linarith only [h,hd']
  · intro lq uu
    have zm := mul_le_mul_of_nonneg_left uu hd.le
    have mf : d/2 ≤ m-1 := by dsimp [m,z]; nlinarith only [zm,sq_nonneg (d*u)]
    have hh := mul_le_mul lq mf (by positivity : 0 ≤ d/2) hq.le
    have jj := mul_le_mul_of_nonneg_left (show 1 ≤ m+1 by linarith) (mul_nonneg hq.le (show 0 ≤ m-1 by linarith))
    change d/8 ≤ q*m^2-q; rw [df]; linarith
  · intro lq uu
    have zlow : 1/2 ≤ 1+z := by linarith
    have zhi : d/2 ≤ -z := by dsimp [z]; linarith [mul_le_mul_of_nonneg_left uu hd.le]
    have h := mul_le_mul zhi zlow (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : 0 ≤ -z)
    have mf : d/4 ≤ 1-m := by dsimp [m]; nlinarith only [h]
    have hh := mul_le_mul lq mf (by positivity : 0 ≤ d/4) hq.le
    have jj := mul_le_mul_of_nonneg_left (show 1 ≤ m+1 by linarith) (mul_nonneg hq.le (show 0 ≤ 1-m by linarith))
    change q*m^2-q ≤ -d/8; rw [df]; linarith

/-- A velocity with magnitude at least 1/2 and jumps smaller than one cannot
    switch from the positive branch to the negative branch. -/
private theorem rise_block {r v : ℕ → ℝ} {n : ℕ} {d : ℝ} (ini : 1/2 ≤ v 0)
    (band : ∀ i ≤ n, 1/2 ≤ |v i|) (jump : ∀ i < n, |v (i+1)-v i| < 1)
    (growth : ∀ i < n, 1/2 ≤ v i → d/8 ≤ r (i+1)-r i) :
    r 0 + (n:ℝ)*d/8 ≤ r n := by
  have recur (i : ℕ) (hi : i ≤ n) : 1/2 ≤ v i ∧ r 0 + (i:ℝ)*d/8 ≤ r i := by
    induction i with
    | zero => simpa using ini
    | succ i ih =>
      obtain ⟨vi,ri⟩ := ih (by omega)
      have lo := (abs_lt.mp (jump i (by omega))).1
      refine ⟨?_, ?_⟩
      · by_cases s : 0 ≤ v (i+1)
        · simpa [abs_of_nonneg s] using band (i+1) hi
        · have br := band (i+1) hi
          rw [abs_of_neg (not_le.mp s)] at br
          linarith
      · push_cast; linarith [growth i (by omega) vi]
  exact (recur n le_rfl).2

/-- A complete block in the central covariance band is too long for either
    sign of the velocity. The incoming phase at the start of the block is free. -/
private theorem phase_exit {r v : ℕ → ℝ} {n : ℕ} {d : ℝ} (span : 4 < (n:ℝ)*d)
    (band : ∀ i ≤ n, 3/4 ≤ r i → r i ≤ 5/4 → 1/2 ≤ |v i|)
    (jump : ∀ i < n, |v (i+1)-v i| < 1)
    (up : ∀ i < n, 3/4 ≤ r i → 1/2 ≤ v i → d/8 ≤ r (i+1)-r i)
    (down : ∀ i < n, 3/4 ≤ r i → v i ≤ -(1/2) → r (i+1)-r i ≤ -d/8) :
    ∃ i ≤ n, r i < 3/4 ∨ 5/4 < r i := by
  by_contra! h
  have vel i (hi : i ≤ n) := band i hi (h i hi).1 (h i hi).2
  by_cases s : 0 ≤ v 0
  · have rv := rise_block (by simpa [abs_of_nonneg s] using vel 0 (Nat.zero_le n)) vel jump
      (fun i hi => up i hi (h i hi.le).1)
    linarith [(h 0 (Nat.zero_le n)).1, (h n le_rfl).2]
  · have vel' : ∀ i ≤ n, 1/2 ≤ |(-v i)| := by simpa only [abs_neg] using vel
    have jt : ∀ i < n, |-v (i+1)-(-v i)| < 1 := by
      intro i hi; rw [show -v (i+1)-(-v i) = -(v (i+1)-v i) by ring, abs_neg]; exact jump i hi
    have neg0 : 1/2 ≤ -v 0 := by simpa [abs_of_neg (not_le.mp s)] using vel 0 (Nat.zero_le n)
    have rv := rise_block (r := fun i => -r i) (v := fun i => -v i) (d := d) neg0 vel' jt
      (fun i hi hh => by linarith [down i hi (h i hi.le).1 (by linarith)])
    linarith [(h 0 (Nat.zero_le n)).2, (h n le_rfl).1]

/-- The selected discrete horizon lies inside the slow-time energy estimate. -/
private theorem pair_time_cap {N k : ℕ} (hN : 16 ≤ N)
    (hk : k ≤ 240000*N^2 + 8*(120000*N) + 1) :
    (k:ℝ)*(pairScale N)^2 ≤ 1/40000 := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have kr : (k:ℝ) ≤ 240000*(N:ℝ)^2+8*(120000*(N:ℝ))+1 := by exact_mod_cast hk
  have rest : (k:ℝ) ≤ 360000*(N:ℝ)^2 := by
    nlinarith only [kr,hn,mul_nonneg hp.le (show 0 ≤ (N:ℝ)-16 by linarith)]
  calc
    (k:ℝ)*(pairScale N)^2 ≤ 360000*(N:ℝ)^2 * (pairScale N)^2 :=
      mul_le_mul_of_nonneg_right rest (sq_nonneg _)
    _ = 1/40000 := by unfold pairScale; field_simp [hp.ne']; ring

theorem interior_pair_obstruction : InteriorPairStatement := by
  intro N hN
  let d := pairScale N
  let x := 2*Real.sqrt (2*d^2)
  let q := scaledQ (d^2) x
  let u := scaledY (d^2) x
  let n := 8*(120000*N)
  let tmax := 240000*N^2 + n + 1
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have npos : (0:ℝ) < N := by linarith
  have hd : 0 < d := by dsimp [d,pairScale]; positivity
  have hs : d ≤ 1/1000 := by
    dsimp [d,pairScale]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have se : Real.sqrt (d^2) = d := Real.sqrt_sq hd.le
  have he : 0 < d^2 := sq_pos_of_pos hd
  have hx : x^2 = 8*d^2 := by dsimp [x]; rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  have bound (k : ℕ) (hk : k ≤ tmax) : 0 < q k ∧ q k ≤ 8 ∧ |u k| ≤ 2 ∧
      (3/4 ≤ q k → q k ≤ 5/4 → 1/2 ≤ |u k|) :=
    oscillation_bounds he (by rw [se]; exact hs) hx k (pair_time_cap hN hk)
  have inc (k : ℕ) (hk : k ≤ tmax) : |q (k+1)-q k| ≤ 1/4 ∧
      |u (k+1)-u k| < 1 ∧
      (3/4 ≤ q k → 1/2 ≤ u k → d/8 ≤ q (k+1)-q k) ∧
      (3/4 ≤ q k → u k ≤ -(1/2) → q (k+1)-q k ≤ -d/8) := by
    obtain ⟨qr, ur⟩ := oscillation_recurrences he x k
    change q (k+1) = q k*(1+(Real.sqrt (d^2)*u k+(Real.sqrt (d^2))^2*(u k)^2))^2 at qr
    change u (k+1) = u k+Real.sqrt (d^2)*(1+2*Real.sqrt (d^2)*u k)*(1-q k) at ur
    rw [se] at qr ur
    have qe : q (k+1)-q k = q k*(1+d*u k+(d*u k)^2)^2-q k := by rw [qr]; ring
    have ue : u (k+1)-u k = d*(1+2*(d*u k))*(1-q k) := by rw [ur]; ring
    rw [qe,ue]
    obtain ⟨hq,hq',hu,_⟩ := bound k hk
    exact increment_bounds hd hs hq hq' hu
  constructor
  · intro k hk
    have hu := (bound k hk).2.2.1
    change |(pairOrbit N k).2 / Real.sqrt (d^2)| ≤ 2 at hu
    rw [se, abs_div, abs_of_pos hd] at hu
    exact (div_le_iff₀ hd).mp hu
  · intro b hb
    have span : 4 < (n:ℝ)*d := by dsimp [n,d,pairScale]; push_cast; field_simp [npos.ne']; linarith
    have within (i : ℕ) (hi : i ≤ n) : b+i ≤ tmax := by dsimp [tmax]; omega
    obtain ⟨i,hi,out⟩ := phase_exit (r := fun i => q (b+i)) (v := fun i => u (b+i)) span
      (fun i hi => (bound (b+i) (within i hi)).2.2.2)
      (fun i hi => (inc (b+i) (within i hi.le)).2.1)
      (fun i hi => (inc (b+i) (within i hi.le)).2.2.1)
      (fun i hi => (inc (b+i) (within i hi.le)).2.2.2)
    refine ⟨b+i, by omega, Nat.add_le_add_left hi b, ?_⟩
    have e : ((pairOrbit N (b+i)).1^2 + (pairOrbit N (b+i+1)).1^2)/(2*(pairScale N)^2) =
        q (b+i) + q (b+i+1) := by rw [add_div]; rfl
    rw [e]
    obtain ⟨ql,qu⟩ := abs_le.mp (inc (b+i) (within i hi)).1
    rcases out with below | above
    · apply (neg_le_abs _).trans'; linarith
    · apply (le_abs_self _).trans'; linarith

/-- A concrete block whose start has strictly positive slow time 1/120000. -/
theorem interior_pair_witness :
    let N : ℕ := 16
    let b : ℕ := 120000*N^2
    (b:ℝ)*(pairScale N)^2 = 1/120000 ∧ ∃ k : ℕ,
      b ≤ k ∧ k ≤ b+8*(120000*N) ∧
      1/4 ≤ |((pairOrbit N k).1^2+(pairOrbit N (k+1)).1^2)/(2*(pairScale N)^2)-2| := by
  constructor
  · norm_num [pairScale]
  · exact (interior_pair_obstruction 16 (by decide)).2 (120000*16^2) (by decide)

#print axioms interior_pair_obstruction
#print axioms interior_pair_witness
end EoS.Confinement

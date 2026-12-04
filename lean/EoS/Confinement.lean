module

public import EoS.Statements
public import EoS.ConfinementLimit

@[expose] public section

noncomputable section
namespace EoS.Confinement

theorem s_deriv (y : ℝ) : HasDerivAt s (1 + 2*y) y := by
  convert (((hasDerivAt_const y (2:ℝ)).add (hasDerivAt_id y)).add ((hasDerivAt_id y).pow 2)) using 1
  · funext t
    rfl
  · simp

theorem partial_x (ε x y : ℝ) :
    HasDerivAt (fun u => loss ε u y) (s y * x) x := by
  convert ((((hasDerivAt_id x).pow 2).const_mul (s y / 2)).add_const (ε * h y)) using 1
  · funext t
    rfl
  · simp
    ring

theorem partial_y (ε x y : ℝ) :
    HasDerivAt (fun v => loss ε x v) ((1+2*y)*(x^2/2-ε)) y := by
  convert (((s_deriv y).div_const 2).mul_const (x^2)).add
    ((s_deriv y).neg.const_mul ε) using 1
  · funext t
    rfl
  · ring

theorem step_eq (ε x y : ℝ) :
    step ε (x, y) =
      (-(1+y+y^2)*x, y + (1+2*y)*(ε-x^2/2)) := by
  simp only [step, (partial_x ε x y).deriv, (partial_y ε x y).deriv, s]
  congr 1 <;> ring

theorem model_data :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ => g z.1 z.2) ∧ ContDiff ℝ ⊤ h ∧
    (∀ y : ℝ, 0 < s y ∧ g 0 y = 0 ∧ ∀ x : ℝ, 0 ≤ g x y) ∧
    (∀ y : ℝ, deriv (fun u : ℝ => deriv (fun v => g v y) u) 0 = s y) ∧
    s 0 = 2 ∧ deriv s 0 = 1 ∧ deriv h 0 = -1 := by
  have hh : HasDerivAt h (-(1+2*0)) 0 := (s_deriv 0).neg
  refine ⟨?_, ?_, ?_, ?_, by norm_num [s], by simpa using (s_deriv 0).deriv,
    by simpa using hh.deriv⟩
  · unfold g s
    fun_prop
  · unfold h s
    fun_prop
  · intro y
    have hs : 0 < s y := by unfold s; nlinarith [sq_nonneg (y+1/2)]
    refine ⟨hs, by simp [g], fun x => ?_⟩
    unfold g
    positivity
  · intro y
    have dx (u : ℝ) : deriv (fun v => g v y) u = s y * u := by
      simpa [loss] using (partial_x 0 u y).deriv
    simp_rw [dx]
    simp

theorem multiplier_pos (y : ℝ) : 0 < 1+y+y^2 := by
  nlinarith [sq_nonneg (y+1/2)]

theorem energy_step {ε q y q' y' : ℝ} (hε : 0 < ε) (hq : 0 < q)
    (hy : -(1/2:ℝ) < y) (hy' : -(1/2:ℝ) < y')
    (hqr : q' = q*(1+y+y^2)^2) (hyr : y'=y+(1+2*y)*(ε-q/2)) :
    q*(y+y^2)^2 + (y'-y)^2 ≤ energy ε q' y' - energy ε q y := by
  let r := 1+y+y^2
  let d := 1+2*y
  let w := ε-q/2
  have hr : 0 < r := multiplier_pos y
  have hd : 0 < d := by dsimp [d]; linarith
  have hd' : 1+2*y' = d*(1+2*w) := by rw [hyr]; dsimp [d,w]; ring
  have hw : 0 < 1+2*w := pos_of_mul_pos_right (hd' ▸ (by linarith : 0 < 1+2*y')) hd.le
  have lq : Real.log q' = Real.log q + 2*Real.log r := by
    rw [hqr, Real.log_mul hq.ne' (pow_ne_zero 2 hr.ne'), Real.log_pow]; norm_num
  have ly : Real.log (1+2*y') = Real.log d + Real.log (1+2*w) := by
    rw [hd', Real.log_mul hd.ne' hw.ne']
  have hyΔ : y'-y = d*w := by rw [hyr]; dsimp [d,w]; ring
  have boundR := Real.log_le_sub_one_of_pos hr
  have boundW := Real.log_le_sub_one_of_pos hw
  calc
    q*(y+y^2)^2+(y'-y)^2 =
        (q*r^2-q) - 4*ε*(r-1) + (d*(d*w)+(d*w)^2) - w := by
      rw [hyΔ]; dsimp [d,r,w]; ring
    _ ≤ (q*r^2-q) - 4*ε*Real.log r + (d*(d*w)+(d*w)^2) - Real.log (1+2*w)/2 := by
      nlinarith [mul_nonneg hε.le (sub_nonneg.mpr boundR)]
    _ = energy ε q' y' - energy ε q y := by
      unfold energy
      rw [ly,lq,hqr,hyr]
      dsimp [d,r,w]
      ring

theorem minimum_energy {ε q y : ℝ} (hε : 0 < ε) (hq : 0 < q) (hy : -(1/2:ℝ) < y) :
    energy ε (2*ε) 0 ≤ energy ε q y := by
  have hp : 0 < 2*ε := by positivity
  have hL := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at hL
  have hP := (le_div_iff₀ hp).mp (show (Real.log q - Real.log (2*ε))+1 ≤ q/(2*ε) by linarith)
  have hY := Real.log_le_sub_one_of_pos (show 0 < 1+2*y by linarith)
  simp only [energy, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, Real.log_one, zero_div, sub_zero]
  nlinarith [sq_nonneg y]

theorem equilibrium_preimage {ε q y : ℝ} (hε : 0 < ε) (hsmall : ε < 1/2)
    (hq : q*(1+y+y^2)^2 = 2*ε) (hy : y+(1+2*y)*(ε-q/2)=0) :
    q = 2*ε ∧ y = 0 := by
  let r := 1+y+y^2
  have hr : 3/4 ≤ r := by dsimp [r]; nlinarith [sq_nonneg (y+1/2)]
  have hprod : -(1/8:ℝ) ≤ (1+2*y)*(1+y) := by nlinarith [sq_nonneg (y+3/4)]
  have hEprod : -(1/16:ℝ) ≤ ε*((1+2*y)*(1+y)) := by
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hprod)]
  have hpos : 0 < r^2+ε*((1+2*y)*(1+y))*(1+r) := by
    have hr' : 0 ≤ 1+r := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hEprod) hr', sq_nonneg (r-3/4)]
  have hfactor : y*(r^2+ε*((1+2*y)*(1+y))*(1+r)) = 0 := by
    calc
      _ = (y+(1+2*y)*(ε-q/2))*r^2 + (1+2*y)/2*(q*r^2-2*ε) := by dsimp [r]; ring
      _ = 0 := by rw [hy, (show q*r^2=2*ε from hq)]; ring
  have hy0 := (mul_eq_zero.mp hfactor).resolve_right hpos.ne'
  exact ⟨by simpa [hy0] using hq, hy0⟩

open Filter Topology

theorem squared_update (ε : ℝ) (z : ℝ × ℝ) :
    (step ε z).1^2 = z.1^2*(1+z.2+z.2^2)^2 ∧
    (step ε z).2 = z.2+(1+2*z.2)*(ε-z.1^2/2) := by
  obtain ⟨x,y⟩ := z
  rw [step_eq]
  exact ⟨by dsimp; ring, rfl⟩

/-- Monotonic energy with the minimum as its limit forces zero drift at the
    first step. Both coordinates are then fixed in the squared-amplitude map. -/
private theorem equilibrium_of_minimum_limit {ε : ℝ} (hε : 0 < ε) (q y : ℕ → ℝ)
    (hq : ∀ k, 0 < q k) (hy : ∀ k, |y k| ≤ 1/4)
    (hr : ∀ k, y (k+1) = y k + (1+2*y k)*(ε-q k/2))
    (hE : ∀ k, q k*(y k+(y k)^2)^2 + (y (k+1)-y k)^2 ≤
      energy ε (q (k+1)) (y (k+1)) - energy ε (q k) (y k))
    (hlim : Tendsto (fun k => energy ε (q k) (y k)) atTop (𝓝 (energy ε (2*ε) 0))) :
    q 0 = 2*ε ∧ y 0 = 0 := by
  let e (k : ℕ) := energy ε (q k) (y k)
  have hmono : Monotone e := by
    apply monotone_nat_of_le_succ
    intro k
    dsimp [e]
    have hpos : 0 ≤ q k*(y k+(y k)^2)^2 := by positivity [hq k]
    linarith [hE k, sq_nonneg (y (k+1)-y k)]
  have hle : e 1 ≤ energy ε (2*ε) 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    exact hmono hk
  have hy0 := (abs_le.mp (hy 0)).1
  have hmin := minimum_energy hε (hq 0) (show -(1/2:ℝ) < y 0 by linarith)
  change energy ε (q 1) (y 1) ≤ _ at hle
  have hzero : q 0 * (y 0 + (y 0)^2)^2 = 0 ∧ (y 1 - y 0)^2 = 0 := by
    have hpos : 0 ≤ q 0 * (y 0 + (y 0)^2)^2 := by positivity [hq 0]
    constructor <;> linarith [hE 0, sq_nonneg (y 1-y 0)]
  have hyterm : y 0 + (y 0)^2 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero.1).resolve_left (hq 0).ne')
  have hyfact : y 0 * (1+y 0) = 0 := by nlinarith
  have y0 := (mul_eq_zero.mp hyfact).resolve_right (by linarith : 1+y 0 ≠ 0)
  have hd := sq_eq_zero_iff.mp hzero.2
  have ht := hr 0
  rw [y0] at hd ht
  exact ⟨by linarith, y0⟩

/-- The complete classification in the original GD coordinates. -/
theorem permanent_confinement : ConfinementStatement := by
  intro ε z₀ hε hsmall hinit
  let q (k : ℕ) := (orbit ε z₀ k).1^2
  let y (k : ℕ) := (orbit ε z₀ k).2
  have hx (k) : q (k+1) = q k*(1+y k+(y k)^2)^2 :=
    (squared_update ε (orbit ε z₀ k)).1
  have hr (k) : y (k+1) = y k+(1+2*y k)*(ε-q k/2) :=
    (squared_update ε (orbit ε z₀ k)).2
  have hq (k) : 0 < q k := by
    induction k with
    | zero => exact sq_pos_of_ne_zero hinit
    | succ k ih => rw [hx]; exact mul_pos ih (pow_pos (multiplier_pos _) _)
  change (∃ N, ∀ k ≥ N, |y k| ≤ 1/4) ↔ q 0 = 2*ε ∧ y 0 = 0
  constructor
  · rintro ⟨N,hN⟩
    let Q (k : ℕ) := q (N+k)
    let Y (k : ℕ) := y (N+k)
    have hQ (k) : 0 < Q k := hq _
    have hY (k) : |Y k| ≤ 1/4 := hN _ (Nat.le_add_right _ _)
    have hX (k) : Q (k+1) = Q k*(1+Y k+(Y k)^2)^2 := hx (N+k)
    have hR (k) : Y (k+1) = Y k + (1+2*Y k)*(ε-Q k/2) := hr (N+k)
    have hdom (k) : -(1/2:ℝ) < Y k := by linarith [(abs_le.mp (hY k)).1]
    have hE (k) := energy_step hε (hQ k) (hdom k) (hdom (k+1)) (hX k) (hR k)
    have hlim := (tendsto_of_energy_step hε Q Y hQ hY hX hR hE).2.2
    have htail : q N = 2*ε ∧ y N = 0 :=
      equilibrium_of_minimum_limit hε Q Y hQ hY hR hE hlim
    have hback (k) : q k = 2*ε ∧ y k = 0 → q 0 = 2*ε ∧ y 0 = 0 := by
      induction k with
      | zero => exact id
      | succ k ih =>
        rintro ⟨h1,h2⟩
        exact ih (equilibrium_preimage hε hsmall ((hx k).symm.trans h1) ((hr k).symm.trans h2))
    exact hback N htail
  · intro h0
    have heq (k) : q k = 2*ε ∧ y k = 0 := by
      induction k with
      | zero => exact h0
      | succ k ih =>
        rw [hx, hr, ih.1, ih.2]
        constructor <;> ring
    exact ⟨0,fun k _ => by rw [(heq k).2]; norm_num⟩

theorem natural_scale_exits {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1/2) (N : ℕ) :
    ∃ k ≥ N, 1/4 < |(orbit ε (Real.sqrt ε, 0) k).2| := by
  by_contra! hbound
  have hcenter := (permanent_confinement ε (Real.sqrt ε, 0) hε hsmall
    (Real.sqrt_pos.mpr hε).ne').1 ⟨N,hbound⟩
  have hbad : (Real.sqrt ε)^2 = 2*ε := hcenter.1
  rw [Real.sq_sqrt hε.le] at hbad
  linarith

/-- On the confined orbit the signed transverse coordinate flips at every step. -/
theorem exact_cycle (ε x : ℝ) (hx : x^2 = 2*ε) (k : ℕ) :
    orbit ε (x,0) k = ((-1:ℝ)^k*x,0) := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    rw [orbit, ih, step_eq, pow_succ (-1:ℝ) k]
    have hsign : ((-1:ℝ)^k)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    rw [mul_pow, hsign, hx]
    congr 1 <;> ring

theorem concrete_confined_and_escaping :
    (∃ N : ℕ, ∀ k ≥ N, |(orbit (1/8) ((1/2:ℝ),0) k).2| ≤ 1/4) ∧
    (∀ N : ℕ, ∃ k ≥ N, 1/4 < |(orbit (1/8) (Real.sqrt (1/8),0) k).2|) := by
  constructor
  · apply (permanent_confinement (1/8) (1/2,0) (by norm_num) (by norm_num) (by norm_num)).2
    norm_num
  · exact natural_scale_exits (by norm_num) (by norm_num)

#print axioms model_data
#print axioms permanent_confinement
#print axioms natural_scale_exits
#print axioms exact_cycle
#print axioms concrete_confined_and_escaping

end EoS.Confinement

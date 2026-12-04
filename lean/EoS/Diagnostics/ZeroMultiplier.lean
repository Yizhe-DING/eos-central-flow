module

public import EoS.Prelude

@[expose] public section

/- A diagnostic for the hypotheses before freezing T0 or T1.
   The algorithm uses both actual partial derivatives of the displayed loss. -/
noncomputable section
namespace EoS.ZeroMultiplier

def s (y : ℝ) : ℝ := (y + 1)^2 + 1
def g (x y : ℝ) : ℝ := s y / 2 * x^2
def h (y : ℝ) : ℝ := -y
def loss (ε x y : ℝ) : ℝ := g x y + ε * h y

theorem smooth_data :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ => g z.1 z.2) ∧ ContDiff ℝ ⊤ h := by
  constructor
  · unfold g s
    fun_prop
  · unfold h
    fun_prop

theorem s_hasDerivAt (y : ℝ) : HasDerivAt s (2 * (y + 1)) y := by
  convert (((hasDerivAt_id y).add_const 1).pow 2).add_const 1 using 1
  · funext t
    rfl
  · simp

theorem partial_x (ε x y : ℝ) :
    HasDerivAt (fun u => loss ε u y) (s y * x) x := by
  convert ((((hasDerivAt_id x).pow 2).const_mul (s y / 2)).add_const (ε * h y))
    using 1
  · funext t
    rfl
  · simp
    ring

theorem partial_y (ε x y : ℝ) :
    HasDerivAt (fun v => loss ε x v) ((y + 1) * x^2 - ε) y := by
  convert (((s_hasDerivAt y).div_const 2).mul_const (x^2)).add
    ((hasDerivAt_id y).neg.const_mul ε) using 1
  · funext t
    rfl
  · simp
    ring

theorem valley_data (y : ℝ) :
    g 0 y = 0 ∧ (∀ x, 0 ≤ g x y) ∧ 0 < s y ∧
    deriv (fun u : ℝ => deriv (fun v => g v y) u) 0 = s y ∧
    s 0 = 2 ∧ deriv s 0 = 2 ∧ deriv h 0 = -1 := by
  have ds := (s_hasDerivAt 0).deriv
  have dh : deriv h 0 = -1 := by
    exact (hasDerivAt_id (0 : ℝ)).neg.deriv
  have dx (u : ℝ) : deriv (fun v => g v y) u = s y * u := by
    simpa [loss] using (partial_x 0 u y).deriv
  refine ⟨by simp [g], ?_, ?_, ?_, by norm_num [s], by simpa using ds, dh⟩
  · intro x
    unfold g s
    positivity
  · unfold s
    positivity
  · simp_rw [dx]
    simp

def step (ε : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 - deriv (fun u => loss ε u z.2) z.1,
   z.2 - deriv (fun v => loss ε z.1 v) z.2)

theorem step_eq (ε x y : ℝ) :
    step ε (x, y) = ((1 - s y) * x, y + ε - (y + 1) * x^2) := by
  simp only [step, (partial_x ε x y).deriv, (partial_y ε x y).deriv]
  congr 1 <;> ring

def orbit (ε x₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, -1)
  | k + 1 => step ε (orbit ε x₀ k)

theorem orbit_after_one (ε x₀ : ℝ) (k : ℕ) :
    orbit ε x₀ (k + 1) = (0, -1 + ((k : ℝ) + 1) * ε) := by
  induction k with
  | zero => simp [orbit, step_eq, s]
  | succ k ih =>
    rw [orbit, ih, step_eq]
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, Nat.cast_succ]
    congr 1
    ring

theorem orbit_positive_time (ε x₀ : ℝ) (k : ℕ) (hk : 0 < k) :
    orbit ε x₀ k = (0, -1 + (k : ℝ) * ε) := by
  cases k with
  | zero => omega
  | succ k => simpa [Nat.cast_succ] using orbit_after_one ε x₀ k

/-- For every positive integer N and every initial transverse coordinate, with
    ε = 1/N the exact orbit hits the threshold at step N, then attains y = 1
    and transverse Hessian 5 at step 2N. -/
theorem crossing_witness (N : ℕ) (hN : 0 < N) (x₀ : ℝ) :
    orbit (1/(N:ℝ)) x₀ N = (0, 0) ∧
    orbit (1/(N:ℝ)) x₀ (2*N) = (0, 1) ∧
    s (orbit (1/(N:ℝ)) x₀ (2*N)).2 = 5 := by
  have hR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [orbit_positive_time _ _ N hN, orbit_positive_time _ _ (2*N) (by omega)]
  push_cast
  field_simp [hR]
  norm_num [s]

theorem concrete_witness :
    orbit (1/10) 1 10 = (0, 0) ∧ orbit (1/10) 1 20 = (0, 1) ∧
    s (orbit (1/10) 1 20).2 = 5 := by
  exact crossing_witness 10 (by decide) 1

/-- At the threshold the first adjacent pair retains the chosen initial
    amplitude exactly, even when x₀ is proportional to the natural scale. -/
theorem threshold_pair (ε a : ℝ) (hε : 0 < ε) :
    ((a * Real.sqrt ε)^2 + (step ε (a * Real.sqrt ε, 0)).1^2) /
      (2*ε) = a^2 := by
  rw [step_eq]
  simp only [s, zero_add, one_pow, mul_pow, Real.sq_sqrt hε.le]
  field_simp
  ring

theorem concrete_threshold_pair (ε : ℝ) (hε : 0 < ε) :
    ((2 * Real.sqrt ε)^2 + (step ε (2 * Real.sqrt ε, 0)).1^2) /
      (2*ε) = 4 := by
  rw [threshold_pair ε 2 hε]
  norm_num

#print axioms smooth_data
#print axioms valley_data
#print axioms step_eq
#print axioms orbit_after_one
#print axioms crossing_witness
#print axioms concrete_witness
#print axioms threshold_pair
#print axioms concrete_threshold_pair

end EoS.ZeroMultiplier

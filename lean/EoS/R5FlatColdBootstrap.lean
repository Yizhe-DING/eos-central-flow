module
public import EoS.R5FlatColdEnergy
@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Cold
open Real

/-- Uniform coercivity for both the hot and the cold side of the oscillator
when strict complementarity and threshold regularity hold on a compact set. -/
theorem energy_coercive (c K : ℝ) (hc : 0 < c) :
    ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∀ b d p l : ℝ, c ≤ b → b ≤ K → c ≤ d →
      a*(1+p^2+exp (2*l)+|l|) ≤ M+energy b d p l := by
  let a := min (1/2:ℝ) (c/8)
  have ap : 0 < a := lt_min (by norm_num) (by positivity)
  have a1 : a ≤ 1/2 := min_le_left _ _
  have ac : a ≤ c/8 := min_le_right _ _
  let M := a+2*(K+a)^2/c
  refine ⟨a,M,ap,by dsimp [M]; positivity,?_⟩
  intro b d p l cb bk cd
  let Q := exp (2*l)
  have hq : 0 ≤ Q := (exp_pos _).le
  have pq := mul_le_mul_of_nonneg_right a1 (sq_nonneg p)
  have qq := mul_le_mul_of_nonneg_right (by linarith : a ≤ d/4) hq
  change a*(1+p^2+Q+|l|) ≤ M+(p^2/2+(-b*l+d*Q/4))
  by_cases hn : l ≤ 0
  · rw [abs_of_nonpos hn]
    have mpos : 0 ≤ 2*(K+a)^2/c := by positivity
    dsimp [M]
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : a ≤ b) (neg_nonneg.mpr hn)]
  · have hl := le_of_not_ge hn
    rw [abs_of_nonneg hl]
    have el : l ≤ exp l := by linarith [add_one_le_exp l]
    have q2 : l^2 ≤ Q := by
      change l^2 ≤ exp (2*l)
      rw [two_mul,exp_add,← sq]
      exact pow_le_pow_left₀ hl el 2
    have quad : (K+a)*l ≤ c/8*l^2+2*(K+a)^2/c := by
      apply (le_of_mul_le_mul_left ?_ hc)
      field_simp
      nlinarith [sq_nonneg (c*l-4*(K+a))]
    have aq := mul_le_mul_of_nonneg_right (by linarith : a+c/8 ≤ d/4) hq
    have qq2 := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ c/8)
    dsimp [M]
    nlinarith [mul_le_mul_of_nonneg_right bk hl]

/-- At the new phase, drifting both Hamiltonian parameters costs their
increments times the old phase size. -/
theorem energy_parameter_change (b d b' d' p l t : ℝ) (ht : |2*t| ≤ 1) :
    |energy b' d' p (l+t)-energy b d p (l+t)| ≤
      |b'-b| * (|l|+1) + |d'-d| * (exp 1*exp (2*l))/4 := by
  have h := abs_le.mp ht
  have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have Lt : |l+t| ≤ |l|+1 := (abs_add_le _ _).trans (add_le_add le_rfl ht1)
  have Qt : exp (2*(l+t)) ≤ exp 1*exp (2*l) := by
    rw [mul_add,exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr h.2) (exp_pos _).le
  rw [show energy b' d' p (l+t)-energy b d p (l+t) =
      -(b'-b)*(l+t)+(d'-d)*exp (2*(l+t))/4 by unfold energy EoS.R3.Action.V; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,abs_div,abs_mul,abs_of_pos (exp_pos _),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  exact add_le_add (mul_le_mul_of_nonneg_left Lt (abs_nonneg _))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Qt (abs_nonneg _)) (by norm_num))

/-- The locally checked estimates at step j may themselves require that all
energies through j obey the candidate cap. The single new endpoint only
needs the one-sided sharpness bound, allowing induction across a first exit. -/
theorem stopped_growth (v s Q : ℕ → ℝ) (n : ℕ) {ε c B K T R : ℝ}
    (he : 0 ≤ ε) (hc : 0 < c) (hb : 0 ≤ B) (hk : 0 ≤ K) (hr : 0 ≤ R)
    (ht : (n:ℝ)*ε ≤ T) (hv : 0 ≤ v 0) (hs : s 0 ≤ R)
    (hq : ∀ j < n, 0 ≤ Q j)
    (local_step : ∀ j < n,
      (∀ i ≤ j, v i ≤ exp (K*(T+(B*T+2*R)/c))*v 0) →
      v (j+1) ≤ (1+K*(ε*(1+Q j)))*v j ∧
        s (j+1)-s j ≤ B*ε-c*(ε*Q j) ∧ -R ≤ s (j+1)) :
    ∀ i ≤ n, v i ≤ exp (K*(T+(B*T+2*R)/c))*v 0 := by
  have Tpos : 0 ≤ T := (by positivity : 0 ≤ (n:ℝ)*ε).trans ht
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro h_in
    cases i with
    | zero =>
      have coeff : 1 ≤ exp (K*(T+(B*T+2*R)/c)) := one_le_exp (by positivity)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right coeff hv
    | succ i =>
      have use {j : ℕ} (hj : j < i+1) :=
        local_step j (by omega) (fun k hk => ih k (by omega) (by omega))
      let weight (j : ℕ) := K*(ε*(1+Q j))
      have grow := weighted_growth v weight (i+1) hv
        (fun j hj => by dsimp [weight]; specialize hq j (by omega); positivity)
        (fun j hj => (use hj).1)
      have budget := intensity_budget s Q hc (i+1) (fun j hj => (use hj).2.1)
      have ts : ((i+1:ℕ):ℝ)*ε ≤ T :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h_in) he).trans ht
      have total : ∑ j ∈ Finset.range (i+1), ε*Q j ≤ (B*T+2*R)/c := by
        apply budget.trans (div_le_div_of_nonneg_right ?_ hc.le)
        have lower := (use (Nat.lt_succ_self i)).2.2
        nlinarith [mul_le_mul_of_nonneg_left ts hb]
      have weights : ∑ j ∈ Finset.range (i+1), weight j =
          K*(((i+1:ℕ):ℝ)*ε + ∑ j ∈ Finset.range (i+1), ε*Q j) := by
        simp [weight,Finset.mul_sum,mul_add,Finset.sum_add_distrib,mul_assoc,mul_left_comm,mul_comm]
      rw [weights] at grow
      exact grow.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (add_le_add ts total) hk)) hv)

/-- The stable component remains controlled by the instantaneous local
forcing scale even if a cold excursion has visited much larger amplitudes.
This geometric estimate uses only a lower bound on the weight ratio. -/
theorem variable_stable_bound (w B : ℕ → ℝ) (n : ℕ) {r r' K A : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ A) (hs : K ≤ A*(r'-r))
    (hB : ∀ j < n, 0 ≤ B j)
    (ratio : ∀ j < n, r'*B j ≤ B (j+1))
    (step : ∀ j < n, w (j+1) ≤ r*w j + K*B j) (init : w 0 ≤ A*B 0) :
    w n ≤ A*B n := by
  induction n with
  | zero => exact init
  | succ n ih =>
    have prev := ih (fun j hj => hB j (by omega)) (fun j hj => ratio j (by omega))
      (fun j hj => step j (by omega))
    have mult := mul_le_mul_of_nonneg_right hs (hB n (by omega))
    apply (step n (by omega)).trans
    nlinarith [mul_le_mul_of_nonneg_left prev hr, mul_le_mul_of_nonneg_left (ratio n (by omega)) ha]

#print axioms energy_coercive
#print axioms energy_parameter_change
#print axioms stopped_growth
#print axioms variable_stable_bound
end EoS.R5.Flat.Cold

module

public import EoS.R4BarrierStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Barrier

open MeasureTheory ProbabilityTheory Filter

/-- Gaussian transition at a fixed, subcritical sharpness and the potential of its drift. -/
theorem frozen_moment_law : FrozenMomentLaw := by
  intro s c hs htwo
  have hd : 0 < 2-s := sub_pos.mpr htwo
  have fixpoint : (1-s)^2*stationary s c+c^2=stationary s c := by
    unfold stationary
    field_simp [hs.ne',hd.ne']
    ring
  have recurrence (m : ℝ) (k : ℕ) : moments s c m k - stationary s c =
      ((1-s)^2)^k*(m-stationary s c) := by
    induction k with
    | zero => simp [moments]
    | succ k ih => rw [moments,pow_succ]; linear_combination (1-s)^2*ih + fixpoint
  refine ⟨?_, ?_, recurrence, ?_, ?_⟩
  · intro a
    let μ := gaussianReal 0 1
    have h₁ : Integrable (fun x : ℝ => x) μ :=
      (memLp_id_gaussianReal (μ:=0) (v:=1) 1).integrable (by norm_num)
    have h₂ : Integrable (fun x : ℝ => x^2) μ :=
      (memLp_id_gaussianReal (μ:=0) (v:=1) 2).integrable_sq
    have hvar := variance_fun_id_gaussianReal (μ:=0) (v:=1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
    have hmean2 : (∫ x : ℝ, x^2 ∂μ) = 1 := by simpa [μ] using hvar
    have eq (x : ℝ) : ((1-s)*a+c*x)^2 =
        (1-s)^2*a^2 + (2*(1-s)*a*c)*x + c^2*x^2 := by ring
    simp_rw [eq]
    rw [integral_add (f:=fun x : ℝ => (1-s)^2*a^2+(2*(1-s)*a*c)*x)
      (g:=fun x : ℝ => c^2*x^2) ((integrable_const _).add (h₁.const_mul _)) (h₂.const_mul _),
      integral_add (integrable_const _) (h₁.const_mul _), integral_const,
      integral_const_mul, integral_const_mul]
    change _ + _ * (∫ x : ℝ, x ∂μ) + _*(∫ x : ℝ, x^2 ∂μ) = _
    rw [hmean2]
    simp [μ]
  · intro m
    constructor
    · intro hm
      unfold stationary
      apply (eq_div_iff (mul_pos hs hd).ne').mpr
      nlinarith
    · rintro rfl
      exact fixpoint
  · intro m
    have hr : (1-s)^2 < 1 := by nlinarith [mul_pos hs hd]
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (1-s)) hr).mul_const
      (m-stationary s c) |>.add_const (stationary s c)
    simp only [zero_mul,zero_add] at h
    exact h.congr (fun k => by linarith [recurrence m k])
  · have d := (((Real.hasDerivAt_log hs.ne').sub
      (((hasDerivAt_id s).const_sub 2).log hd.ne')).const_mul (c^2/4))
    convert d using 1
    · rfl
    · unfold stationary
      simp
      field_simp
      ring

theorem frozen_instance : stationary 1 1 = 1 ∧ HasDerivAt (barrier 1) (1/2) 1 := by
  have h := (frozen_moment_law 1 1 (by norm_num) (by norm_num)).2.2.2.2
  norm_num [stationary] at h ⊢
  exact h

example : type_of% frozen_moment_law = FrozenMomentLaw := rfl
#print axioms frozen_moment_law
#print axioms frozen_instance
end EoS.R4.Barrier

module

public import EoS.ActionR2Statement

@[expose] public section
noncomputable section
namespace EoS.ClassA

theorem potential_right (ℓ : ℝ) (hp : 0 ≤ ℓ) :
    (ℓ-1)^2/4 ≤ frozenV ℓ := by
  have hexp := pow_le_pow_left₀ (by linarith : 0 ≤ ℓ+1) (Real.add_one_le_exp ℓ) 2
  rw [frozenV, two_mul, Real.exp_add]
  nlinarith only [hexp]

/-- At the crossing, Hamilton's momentum on the level set of the seed is
bounded above on its full support and bounded below on [-E/2,0]. -/
theorem entry_action : EntryActionStatement := by
  intro E hE
  have henergy : frozenV (-E) ≤ E+1 := by
    have := Real.exp_le_one_iff.mpr (by linarith : 2*(-E) ≤ 0)
    unfold frozenV
    linarith
  have continuousP : Continuous (seedMomentum E) := by
    unfold seedMomentum frozenV
    fun_prop
  have pInt (a b : ℝ) := continuousP.intervalIntegrable (μ := MeasureTheory.volume) a b
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ hℓ
    apply Real.sqrt_eq_zero_of_nonpos
    rcases hℓ with hleft | hright
    · have hV : -ℓ ≤ frozenV ℓ := by
        unfold frozenV
        linarith [Real.exp_pos (2*ℓ)]
      linarith
    · have hpol := potential_right ℓ (by linarith)
      nlinarith [mul_nonneg (show 0 ≤ ℓ-4 by linarith) (show 0 ≤ ℓ+2 by linarith)]
  · have hlo : ∀ ℓ ∈ Set.Icc (-(E/2)) 0, Real.sqrt E/2 ≤ seedMomentum E ℓ := by
      intro ℓ hℓ
      obtain ⟨hl,hr⟩ := hℓ
      have hexp : Real.exp (2*ℓ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      apply Real.le_sqrt_of_sq_le
      unfold frozenV
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ E), Real.exp_pos (2*(-E))]
    have hshort := intervalIntegral.integral_mono_on (by linarith : -(E/2) ≤ 0)
      intervalIntegrable_const (pInt _ _) hlo
    rw [intervalIntegral.integral_const, smul_eq_mul] at hshort
    have hwide := intervalIntegral.integral_mono_interval
      (show -(2*(E+1)) ≤ -(E/2) by linarith) (show -(E/2) ≤ 0 by linarith)
      (show 0 ≤ 4*(E+1) by linarith)
      (Filter.Eventually.of_forall (fun ℓ => Real.sqrt_nonneg _)) (pInt _ _)
    change (∫ t in -(E/2)..0, seedMomentum E t) ≤
      ∫ t in -(2*(E+1))..4*(E+1), seedMomentum E t at hwide
    unfold seedAction
    rw [show E*Real.sqrt E/(4*Real.pi) = (E*Real.sqrt E/4)/Real.pi by ring]
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    linarith
  · have hbound (ℓ : ℝ) : seedMomentum E ℓ ≤ 2*Real.sqrt (1+E) := by
      have vn : 0 ≤ frozenV ℓ := by
        by_cases hℓ : 0 ≤ ℓ
        · exact (div_nonneg (sq_nonneg _) (by norm_num)).trans (potential_right ℓ hℓ)
        · unfold frozenV
          linarith [Real.exp_pos (2*ℓ)]
      apply (Real.sqrt_le_left (by positivity)).2
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1+E)]
    have hb := intervalIntegral.integral_mono_on (show -(2*(E+1)) ≤ 4*(E+1) by linarith)
      (pInt _ _) intervalIntegrable_const (fun ℓ _ => hbound ℓ)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hb
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    linarith

theorem entry_action_at_one :
    1 * Real.sqrt 1 / (4*Real.pi) ≤ seedAction 1 ∧
    seedAction 1 ≤ 12*(1+1)*Real.sqrt (1+1)/Real.pi :=
  (entry_action 1 le_rfl).2

end EoS.ClassA

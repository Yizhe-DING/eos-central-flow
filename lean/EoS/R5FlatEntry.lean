module

public import EoS.R5FlatStatement

public section
noncomputable section
namespace EoS.R5.Flat

variable {m q : ℕ}

private theorem continuous_normal_drive (D : Data m q) :
    Continuous (fun y : Vec m => grad (fun x => D.h (y,x)) 0) := by
  have H : Continuous (fun y : Vec m => fderiv ℝ (fun x : Vec (q+1) => D.h (y,x)) 0) :=
    (ContDiff.fderiv (f := fun y x => D.h (y,x)) (g := fun _ => 0) (n := 0)
      D.smoothH contDiff_const (by simp)).continuous
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun i => H.clm_apply
    (continuous_const (y := EuclideanSpace.single i (1:ℝ)))))

/-- Uniform in the normal seed, its sign, its depth, and the initial stable
vector. The compact ball to which the smooth normal drive is restricted is
independent of ε. The top eigenvalue exceeds one throughout the entry set. -/
theorem entry_normal_bound (D : Data m q) (y₀ : Vec m) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε E p, 0 < ε → ε ≤ 1 → 0 ≤ E → Entry D B ε E y₀ p →
      ‖p.2‖ ≤ C*Real.sqrt ε := by
  let drive := fun y : Vec m => grad (fun x => D.h (y,x)) 0
  obtain ⟨H,hH⟩ := (isCompact_closedBall y₀ B).bddAbove_image
    (continuous_normal_drive D).norm.continuousOn
  refine ⟨1+B+|H|,by positivity,?_⟩
  intro ε E p he he1 hE hentry
  obtain ⟨hy,hd,hperp,hseed⟩ := hentry
  have hr := Real.sqrt_nonneg ε
  have hr1 := Real.sqrt_le_one.mpr he1
  have her : ε ≤ Real.sqrt ε := by
    nlinarith [Real.sq_sqrt he.le, mul_nonneg hr (sub_nonneg.mpr hr1)]
  have in_ball : p.1 ∈ Metric.closedBall y₀ B := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact hd.trans (mul_le_of_le_one_right hB hr1)
  have hdv : ‖drive p.1‖ ≤ |H| := (hH ⟨p.1,in_ball,rfl⟩).trans (le_abs_self _)
  have unit := D.unit p.1 hy
  have hs : 1 ≤ D.s p.1 := by linarith [D.top_sep p.1 hy,D.gap_le_one]
  let a := inner ℝ (D.v p.1) p.2
  let shift := ε * inner ℝ (D.v p.1) (drive p.1) / D.s p.1
  change |a+shift| = Real.sqrt ε*Real.exp (-E) at hseed
  have hi : |inner ℝ (D.v p.1) (drive p.1)| ≤ |H| :=
    (abs_real_inner_le_norm _ _).trans (by rw [unit,one_mul]; exact hdv)
  have hshift : |shift| ≤ ε*|H| := by
    dsimp [shift]
    rw [abs_div,abs_mul,abs_of_pos he,abs_of_pos (by linarith : 0 < D.s p.1)]
    exact (div_le_self (by positivity) hs).trans (mul_le_mul_of_nonneg_left hi he.le)
  have ha : |a| ≤ Real.sqrt ε + ε*|H| := calc
    |a| = |(a+shift)-shift| := by rw [add_sub_cancel_right]
    _ ≤ |a+shift| + |shift| := abs_sub _ _
    _ ≤ Real.sqrt ε + ε*|H| := by
      rw [hseed]
      exact add_le_add (mul_le_of_le_one_right hr (Real.exp_le_one_iff.mpr (by linarith))) hshift
  have hp : p.2 = perp D p.1 p.2 + a • D.v p.1 := by simp [perp,a]
  calc
    ‖p.2‖ = ‖perp D p.1 p.2+a • D.v p.1‖ := congrArg norm hp
    _ ≤ ‖perp D p.1 p.2‖ + ‖a • D.v p.1‖ := norm_add_le _ _
    _ ≤ B*ε + (Real.sqrt ε + ε*|H|) := by
      rw [norm_smul,Real.norm_eq_abs,unit,mul_one]
      exact add_le_add hperp ha
    _ ≤ (1+B+|H|)*Real.sqrt ε := by
      nlinarith [mul_le_mul_of_nonneg_left her hB, mul_le_mul_of_nonneg_right her (abs_nonneg H)]

/-- The k=0 conclusion of tracking, even without the upper bound on E. -/
theorem tracking_at_entry (D : Data m q) (y₀ : Vec m) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε E p, 0 < ε → ε ≤ 1 → 0 ≤ E → Entry D B ε E y₀ p →
      p.1 ∈ D.openSet ∧ ‖p.1-y₀‖+‖p.2‖ ≤ C*Real.sqrt (ε*(1+E)) := by
  obtain ⟨A,hA,hN⟩ := entry_normal_bound D y₀ B hB
  refine ⟨B+A,by linarith,?_⟩
  intro ε E p he he1 hE hentry
  refine ⟨hentry.1,?_⟩
  calc
    ‖p.1-y₀‖+‖p.2‖ ≤ B*Real.sqrt ε+A*Real.sqrt ε :=
      add_le_add hentry.2.1 (hN ε E p he he1 hE hentry)
    _ = (B+A)*Real.sqrt ε := by ring
    _ ≤ (B+A)*Real.sqrt (ε*(1+E)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [mul_nonneg he.le hE])) (by linarith)

/-- Uniform relative error for a signed displacement when the reference center
moves by at most K ε². Neither a smooth selection of the center nor a lower
bound on the sign of the displacement is needed. -/
theorem entry_quadratic_shift (K θ : ℝ) (hK : 0 ≤ K) (hθ : θ < 3/2) :
    ∀ η : ℝ, 0 < η → ∃ μ : ℝ, 0 < μ ∧ ∀ ε E a correction : ℝ,
      0 < ε → ε ≤ μ → E ≤ θ * Real.log (1/ε) →
      |a| = Real.sqrt ε * Real.exp (-E) → |correction| ≤ K*ε^2 →
      abs (|a-correction|-|a|) ≤ η*|a| := by
  intro η hη
  let r : ℝ := 3/2-θ
  have hr : 0 < r := sub_pos.mpr hθ
  have cont : ContinuousAt (fun x : ℝ => K*x^r) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 r (Or.inr hr.le))
  obtain ⟨δ,hδ,near⟩ := Metric.continuousAt_iff.mp cont η hη
  refine ⟨δ/2, by positivity, ?_⟩
  intro ε E a correction he hε hE ha hcor
  have hsmall := near (x := ε) (by rw [Real.dist_eq,sub_zero,abs_of_pos he]; linarith)
  simp only [Real.zero_rpow hr.ne',mul_zero,Real.dist_eq,sub_zero] at hsmall
  rw [abs_of_nonneg (mul_nonneg hK (Real.rpow_nonneg he.le r))] at hsmall
  have hk : K*ε^r ≤ η := hsmall.le
  have seed : ε^(θ+(1/2:ℝ)) ≤ |a| := by
    rw [ha,Real.rpow_add he,← Real.sqrt_eq_rpow,mul_comm (ε^θ)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [Real.rpow_def_of_pos he,Real.exp_le_exp]
    rw [one_div,Real.log_inv] at hE
    linarith
  have factor : ε^2 = ε^r*ε^(θ+(1/2:ℝ)) := by
    rw [← Real.rpow_add he,show r+(θ+1/2) = 2 by dsimp [r]; ring]
    norm_num
  have herr := abs_abs_sub_abs_le_abs_sub (a-correction) a
  rw [show a-correction-a = -correction by ring,abs_neg] at herr
  calc
    abs (|a-correction|-|a|) ≤ |correction| := herr
    _ ≤ K*ε^2 := hcor
    _ = (K*ε^r)*ε^(θ+(1/2:ℝ)) := by rw [factor]; ring
    _ ≤ η*|a| := mul_le_mul hk seed (Real.rpow_nonneg he.le _) hη.le

#print axioms entry_normal_bound
#print axioms tracking_at_entry
#print axioms entry_quadratic_shift

end EoS.R5.Flat

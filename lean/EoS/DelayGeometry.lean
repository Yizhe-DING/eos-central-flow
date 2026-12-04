module

public import EoS.Delay

@[expose] public section
noncomputable section
namespace EoS.Delay

/-- The diagonal transverse Hessian at the valley has a uniformly simple top
    eigenvalue. The perturbation is affine along the two valley coordinates. -/
theorem geometry (y w : ℝ) :
    loss 0 0 0 y w = 0 ∧ (∀ x r, 0 ≤ loss 0 x r y w) ∧
    3/4 ≤ s y-1 ∧ s 0 = 2 ∧ deriv s 0 = 1 ∧
    deriv (fun v : ℝ => -(v+w)) y = -1 ∧ deriv (fun v : ℝ => -(y+v)) w = -1 := by
  have ds := (((hasDerivAt_id (0:ℝ)).const_add 2).add ((hasDerivAt_id (0:ℝ)).pow 2))
  change HasDerivAt s _ 0 at ds
  refine ⟨by simp [loss], ?_, ?_, by norm_num [s], by rw [ds.deriv]; norm_num,
    by simp,
    by simp⟩
  · intro x r
    have hp : 0 ≤ s y := by unfold s; nlinarith [sq_nonneg (y+1/2)]
    simp only [loss, zero_mul, sub_zero]; positivity
  · unfold s; nlinarith [sq_nonneg (y+1/2)]

theorem actual_hessian (r y w : ℝ) :
    deriv (fun u => deriv (fun x => loss 0 x r y w) u) 0 = s y ∧
    deriv (fun u => deriv (fun v => loss 0 0 v y w) u) 0 = 1 ∧
    deriv (fun v => deriv (fun x => loss 0 x v y w) 0) 0 = 0 := by
  have dx (a b : ℝ) : deriv (fun u => loss 0 u b y w) a = s y*a := by
    have e := congrArg Point.x (step_eq 0 ⟨a,b,y,w⟩)
    dsimp [step] at e
    unfold s
    linarith
  have dr (b : ℝ) : deriv (fun u => loss 0 0 u y w) b = b := by
    have e := congrArg Point.r (step_eq 0 ⟨0,b,y,w⟩)
    dsimp [step] at e
    linarith
  simp_rw [dx, dr]
  simp

theorem smooth_data (ε : ℝ) : ContDiff ℝ ⊤
    (fun z : (ℝ × ℝ) × (ℝ × ℝ) => loss ε z.1.1 z.1.2 z.2.1 z.2.2) := by
  unfold loss s
  fun_prop

/-- The reference stays feasible and travels at unit tangential speed.
    Along its first coordinate the projected velocity changes from one to zero. -/
theorem projected_path {t : ℝ} (ht : 0 ≤ t) :
    s (projectedY t) ≤ 2 ∧
    (t < 1/4 → HasDerivAt projectedY 1 t) ∧
    (1/4 < t → HasDerivAt projectedY 0 t) ∧
    (1/4 ≤ t → projectedY t = 0) := by
  have lo : -(1/4) ≤ projectedY t := by unfold projectedY; apply le_min <;> linarith
  have hi : projectedY t ≤ 0 := min_le_right _ _
  refine ⟨?_, ?_, ?_, fun h => min_eq_right (by linarith)⟩
  · unfold s
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hi (show 0 ≤ 1+projectedY t by linarith)]
  · intro h
    apply ((hasDerivAt_id t).sub_const (1/4)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with u hu
    exact min_eq_left (by linarith)
  · intro h
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with u hu
    exact min_eq_right (by linarith)

theorem delay_instance : (orbit 1 0).x ≠ 0 ∧
    1/128 ≤ (orbit 1 17).y - projectedY ((17:ℝ)*εN 1) := by
  have h := delay_lower_bound 1 (by decide)
  exact ⟨h.1 0, (h.2 17 (by decide) (by decide)).1⟩

#print axioms geometry
#print axioms actual_hessian
#print axioms projected_path
#print axioms delay_instance
end EoS.Delay

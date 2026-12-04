module

public import EoS.GenericR2Statement

@[expose] public section
noncomputable section
namespace EoS.TwoMode

/-- At fixed nonzero amplitudes the determinant is affine in the first
diagonal entry of U, with nonzero slope −ab. -/
theorem generic_data : GenericDataStatement := by
  constructor
  · have H : Continuous (fun p : Initial =>
        angular p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
      unfold angular
      fun_prop
    exact (isOpen_ne.preimage (continuous_fst (X:=ℝ))).inter
      ((isOpen_ne.preimage (continuous_fst.comp continuous_snd)).inter (isOpen_ne.preimage H))
  · rintro ⟨a,b,u,v,w⟩ ha hb
    change a ≠ 0 at ha
    change b ≠ 0 at hb
    by_cases h : angular a b u v w ≠ 0
    · exact subset_closure (show (a,b,u,v,w) ∈ generic from ⟨ha,hb,h⟩)
    push Not at h
    apply Metric.mem_closure_iff.mpr
    intro ε he
    refine ⟨(a,b,u+ε/2,v,w), ⟨ha,hb,?_⟩, ?_⟩
    · change angular a b (u+ε/2) v w ≠ 0
      have hh : angular a b (u+ε/2) v w = angular a b u v w - a*b*(ε/2) := by
        unfold angular; ring
      rw [hh,h,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha hb) (by positivity))
    · have hdis : dist u (u+ε/2) = ε/2 := by
        rw [Real.dist_eq, show u-(u+ε/2) = -(ε/2) by ring, abs_neg, abs_of_pos (by positivity)]
      simp [Prod.dist_eq, hdis, max_lt_iff, he, show ε/2 < ε by linarith]

/-- The rotating solution, started at phase π/4, satisfies the generic
hypotheses and has both initial transverse entries nonzero. -/
theorem generic_orbit_witness :
    ∃ a b u v w : ℝ → ℝ, Solves a b u v w ∧
      (a 0,b 0,u 0,v 0,w 0) ∈ generic := by
  let c := fun t : ℝ => Real.cos (t+Real.pi/4)
  let s := fun t : ℝ => Real.sin (t+Real.pi/4)
  refine ⟨fun t => 2*c t, fun t => 2*s t,
    fun t => -2*s t*c t, fun t => c t^2-s t^2, fun t => 2*s t*c t, ?_, ?_⟩
  · intro t
    have hc : HasDerivAt c (-s t) t := by
      simpa [c,s, Function.comp_def] using (Real.hasDerivAt_cos (t+Real.pi/4)).comp t
        ((hasDerivAt_id t).add_const (Real.pi/4))
    have hs : HasDerivAt s (c t) t := by
      simpa [c,s, Function.comp_def] using (Real.hasDerivAt_sin (t+Real.pi/4)).comp t
        ((hasDerivAt_id t).add_const (Real.pi/4))
    have H : s t^2+c t^2 = 1 := Real.sin_sq_add_cos_sq _
    have Hs := congrArg (fun z : ℝ => z*s t) H
    have Hc := congrArg (fun z : ℝ => z*c t) H
    refine ⟨?_,?_,?_,?_,?_⟩
    · convert hc.const_mul 2 using 1
      nlinarith only [Hs]
    · convert hs.const_mul 2 using 1
      nlinarith only [Hc]
    · convert ((hs.const_mul (-2)).mul hc) using 1
      nlinarith only [H]
    · convert ((hc.pow 2).sub (hs.pow 2)) using 1
      ring
    · convert ((hs.const_mul 2).mul hc) using 1
      nlinarith only [H]
  · simp only [generic, Set.mem_ofPred_eq, c, s, zero_add, Real.cos_pi_div_four,
      Real.sin_pi_div_four, angular]
    refine ⟨by positivity, by positivity, ?_⟩
    norm_num

end EoS.TwoMode

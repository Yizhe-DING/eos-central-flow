module

public import EoS.Statements
public import EoS.TwoModeData

@[expose] public section

noncomputable section
namespace EoS.TwoMode

private def rotA (t : ℝ) : ℝ := 2 * Real.cos t
private def rotB (t : ℝ) : ℝ := 2 * Real.sin t
private def rotU (t : ℝ) : ℝ := -2 * Real.sin t * Real.cos t
private def rotV (t : ℝ) : ℝ := Real.cos t ^ 2 - Real.sin t ^ 2
private def rotW (t : ℝ) : ℝ := 2 * Real.sin t * Real.cos t

private theorem rotating_solves : Solves rotA rotB rotU rotV rotW := by
  intro t
  have hs := Real.hasDerivAt_sin t
  have hc := Real.hasDerivAt_cos t
  have circle := Real.sin_sq_add_cos_sq t
  have sinCircle := congrArg (fun z : ℝ => z * Real.sin t) circle
  have cosCircle := congrArg (fun z : ℝ => z * Real.cos t) circle
  unfold rotA rotB rotU rotV rotW
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert hc.const_mul 2 using 1
    nlinarith only [sinCircle]
  · convert hs.const_mul 2 using 1
    nlinarith only [cosCircle]
  · convert ((hs.const_mul (-2)).mul hc) using 1
    nlinarith only [circle]
  · convert ((hc.pow 2).sub (hs.pow 2)) using 1
    ring
  · convert ((hs.const_mul 2).mul hc) using 1
    nlinarith only [circle]

/-- A nonconstant joint solution of period 2π with transverse directions
    spanning the critical plane, for the explicit polynomial valley data. -/
theorem two_mode_periodic : PeriodicStatement := by
  refine ⟨rotA, rotB, rotU, rotV, rotW, rotating_solves, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; simp [rotA, Real.cos_periodic t]
  · intro t; simp [rotB, Real.sin_periodic t]
  · intro t; simp [rotU, Real.sin_periodic t, Real.cos_periodic t]
  · intro t; simp [rotV, Real.sin_periodic t, Real.cos_periodic t]
  · intro t; simp [rotW, Real.sin_periodic t, Real.cos_periodic t]
  · simp [rotA, rotB]

/-- The same coefficients allow an orbit supported on the first coordinate,
    along which the other diagonal entry of U escapes linearly. -/
theorem two_mode_escape : EscapeStatement := by
  let r := Real.sqrt 2
  have hr : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨fun _ => r, fun _ => 0, fun _ => 0, fun _ => 0, fun t => 2*t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simp only [zero_mul, mul_zero, add_zero, hr, sub_self, zero_pow (by decide : 2 ≠ 0),
      sub_zero, neg_zero]
    exact ⟨hasDerivAt_const t r, hasDerivAt_const t 0, hasDerivAt_const t 0,
      hasDerivAt_const t 0, by simpa using (hasDerivAt_id t).const_mul 2⟩
  · intro t; dsimp [r]; positivity
  · intro t; rfl
  · intro t; rfl
  · exact Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
  · intro T _; simp

#print axioms two_mode_periodic
#print axioms two_mode_escape
end EoS.TwoMode

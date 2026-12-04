module

public import EoS.TwoModeR2Statement

@[expose] public section
noncomputable section
namespace EoS.TwoMode

theorem axis_instability : AxisInstabilityStatement := by
  intro ρ hρ
  let B : ℝ := min (ρ/4) (1/4)
  have hB : 0 < B := lt_min (by positivity) (by norm_num)
  have hb : B ≤ 1/4 := min_le_right _ _
  have hbρ : B ≤ ρ/4 := min_le_left _ _
  have hb2 := mul_self_le_mul_self hB.le hb
  let A := Real.sqrt (2-B^2)
  have ha2 : A^2 = 2-B^2 := Real.sq_sqrt (by nlinarith)
  have hA : 0 < A := Real.sqrt_pos.mpr (by nlinarith)
  have h1 : 1 ≤ A := by nlinarith
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hnear : A ≤ Real.sqrt 2 := by dsimp [A]; apply Real.sqrt_le_sqrt; nlinarith
  have hd : Real.sqrt 2 - A ≤ B := by
    have hh := mul_nonneg (sub_nonneg.mpr hnear) (show 0 ≤ Real.sqrt 2 + A - 1 by linarith [Real.sqrt_nonneg (2:ℝ)])
    nlinarith [mul_nonneg hB.le (show 0 ≤ 1-B by linarith)]
  refine ⟨fun _ => A, fun _ => B, fun t => B^2*t, fun t => -(A*B)*t, fun t => A^2*t, ?_, hA,hB,?_,by simp,by simp,by simp,?_⟩
  · intro t
    dsimp
    refine ⟨?_,?_,?_,?_,?_⟩
    · convert hasDerivAt_const t A using 1; ring
    · convert hasDerivAt_const t B using 1; ring
    · convert (hasDerivAt_id t).const_mul (B^2) using 1; simp; linarith
    · simpa using (hasDerivAt_id t).const_mul (-(A*B))
    · convert (hasDerivAt_id t).const_mul (A^2) using 1; simp; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hnear), abs_of_pos hB]
    linarith
  · intro R
    let t := (|R|+1)/(A*B)
    have ht : 0 < t := by dsimp [t]; positivity
    refine ⟨t,ht.le,?_⟩
    have ht' : A*B*t = |R|+1 := by dsimp [t]; field_simp
    change R < |-(A*B)*t|
    rw [neg_mul, abs_neg, abs_of_pos (by positivity)]
    linarith [le_abs_self R]

theorem axis_instance : (0:ℝ) < 1 := by norm_num

end EoS.TwoMode

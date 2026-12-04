module

public import EoS.R3ChartCoords
public import EoS.R3Circle
public import EoS.R3Action
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
noncomputable section
namespace EoS.R3.Action

private theorem turn_integral (e R : ℝ) (hr : 0 ≤ R) (he : R^2=2*e-1) :
    J e = (∫ x in chartInv (-R)..chartInv R, Real.sqrt (2*(e-W x)))/Real.pi := by
  let f (x : ℝ) := Real.sqrt (2*(e-W x))
  have hs₁ : Function.support f ⊆ Set.Ioc (-(radius e)) (radius e) := by
    intro x hx
    by_contra h
    have hu : radius e ≤ |x| := by
      by_cases hl : -(radius e) < x
      · have : radius e < x := lt_of_not_ge (fun hh => h ⟨hl,hh⟩)
        linarith [le_abs_self x]
      · linarith [neg_abs_le x]
    exact hx ((scaling 1 1 zero_lt_one zero_lt_one).2.1 e x hu)
  have hs₂ : Function.support f ⊆ Set.Ioc (chartInv (-R)) (chartInv R) := by
    intro x hx
    by_contra h
    have hv : R^2 ≤ chartG x^2 := by
      by_cases hl : chartInv (-R) < x
      · have hlt : chartInv R < x := lt_of_not_ge (fun hh => h ⟨hl,hh⟩)
        have hle := chart_mono.monotone hlt.le
        rw [chart_right] at hle
        exact pow_le_pow_left₀ hr hle 2
      · have hle := chart_mono.monotone (le_of_not_gt hl)
        rw [chart_right] at hle
        nlinarith only [pow_le_pow_left₀ hr (show R ≤ -chartG x by linarith) 2]
    exact hx (Real.sqrt_eq_zero_of_nonpos (by linarith only [hv,he,chart_square x]))
  change (∫ x in -(radius e)..(radius e), f x)/Real.pi =
    (∫ x in chartInv (-R)..chartInv R, f x)/Real.pi
  rw [intervalIntegral.integral_eq_integral_of_support_subset hs₁,
    intervalIntegral.integral_eq_integral_of_support_subset hs₂]

private theorem half_cycle (e R : ℝ) (hr : 0 ≤ R) (he : R^2=2*e-1) :
    J e = (∫ t in (0:ℝ)..Real.pi, (R*Real.sin t)^2*density (-R*Real.cos t))/Real.pi := by
  let f (t : ℝ) := chartInv (-R*Real.cos t)
  let d (t : ℝ) := density (-R*Real.cos t)*(R*Real.sin t)
  let m (x : ℝ) := Real.sqrt (2*(e-W x))
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    have inv := (chart_inv_smooth.differentiable (by simp) (-R*Real.cos t)).hasDerivAt
    convert inv.comp t ((Real.hasDerivAt_cos t).const_mul (-R)) using 1
    all_goals first | rfl | (change density _ * _ = deriv chartInv _ * _; dsimp [density]; ring)
  have hc : Continuous d := by
    exact (density_smooth.continuous.comp (continuous_const.mul Real.continuous_cos)).mul (continuous_const.mul Real.continuous_sin)
  have hm : Continuous m := by dsimp [m,W]; fun_prop
  have sub := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=Real.pi) (g:=m)
    (fun t _ => hd t) hc.continuousOn hm
  have rhs (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) Real.pi) :
      (m ∘ f) t*d t = (R*Real.sin t)^2*density (-R*Real.cos t) := by
    rw [Set.uIcc_of_le Real.pi_pos.le] at ht
    have hu := chart_square (f t)
    change chartG (chartInv (-R*Real.cos t))^2 = _ at hu
    rw [chart_right] at hu
    have hi : 2*(e-W (f t)) = (R*Real.sin t)^2 := by
      nlinarith only [he,hu,congrArg (· * R^2) (Real.sin_sq_add_cos_sq t)]
    dsimp only [Function.comp_apply,m,d]
    rw [hi,Real.sqrt_sq (mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2))]
    ring
  have ht := intervalIntegral.integral_congr (μ:=MeasureTheory.volume) rhs
  rw [turn_integral e R hr he]
  have h0 : f 0=chartInv (-R) := by simp [f]
  have hπ : f Real.pi=chartInv R := by simp [f]
  rw [h0,hπ] at sub
  rw [←sub,ht]

private theorem ray (b e R : ℝ) (hr : 0 ≤ R) (he : R^2=2*e-1) :
    J e = circleMean (fun p => p.2.2^2*density p.2.1) (b,-R,0) := by
  let f (t : ℝ) := (R*Real.sin t)^2*density (-R*Real.cos t)
  have hc : Continuous f := ((continuous_const.mul Real.continuous_sin).pow 2).mul (density_smooth.continuous.comp (continuous_const.mul Real.continuous_cos))
  have ref (t : ℝ) : f (2*Real.pi-t) = f t := by
    simp [f,Real.sin_sub,Real.cos_sub]
  have hs := intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi) f (2*Real.pi)
  simp_rw [ref] at hs
  rw [sub_zero,show 2*Real.pi-Real.pi=Real.pi by ring] at hs
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=MeasureTheory.volume) 0 Real.pi)
    (hc.intervalIntegrable Real.pi (2*Real.pi))
  rw [←hs] at ha
  have heq : circleMean (fun p => p.2.2^2*density p.2.1) (b,-R,0) =
      (∫ t in (0:ℝ)..2*Real.pi,f t)/(2*Real.pi) := by simp [f,circleMean,rotate]
  rw [heq,half_cycle e R hr he]
  change (∫ t in (0:ℝ)..Real.pi,f t)/Real.pi = _
  rw [←ha]; ring

private theorem on_ray (b Q y R : ℝ) (hr : 0 ≤ R) (he : R^2=Q^2+y^2) :
    ∃ t, rotate t (b,-R,0) = (b,Q,y) := by
  rcases eq_or_lt_of_le hr with hz | hp
  · subst R
    have hQ : Q=0 := by by_contra hn; nlinarith only [he,sq_pos_of_ne_zero hn,sq_nonneg y]
    have hy : y=0 := by by_contra hn; nlinarith only [he,sq_nonneg Q,sq_pos_of_ne_zero hn]
    exact ⟨0,by simp [rotate,hQ,hy]⟩
  let v := -Q/R
  have hv : |Q| ≤ R := abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg y]) hr)
  have hcos : Real.cos (Real.arccos v) = v := Real.cos_arccos
    ((le_div_iff₀ hp).mpr (by linarith [(abs_le.mp hv).2])) ((div_le_iff₀ hp).mpr (by linarith [(abs_le.mp hv).1]))
  have hsin : R*Real.sin (Real.arccos v) = |y| := by
    have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg v) (Real.arccos_le_pi v)
    have h1 := congrArg (· * R^2) (Real.sin_sq_add_cos_sq (Real.arccos v))
    rw [hcos] at h1
    have cancel : v^2*R^2=Q^2 := by dsimp [v]; field_simp
    apply (sq_eq_sq₀ (mul_nonneg hr hpos) (abs_nonneg y)).mp
    nlinarith only [he,h1,cancel,sq_abs y]
  have hc : -R*v=Q := by dsimp [v]; field_simp
  by_cases hy : 0 ≤ y
  · exact ⟨Real.arccos v,by simp [rotate,hcos,hc,hsin,abs_of_nonneg hy]⟩
  · exact ⟨-Real.arccos v,by simp [rotate,hcos,hc,hsin,abs_of_neg (lt_of_not_ge hy)]⟩

theorem envF_eq_circle {b l u : ℝ} (hb : 0 < b) :
    envF b l u = Real.sqrt b * circleMean (fun p => p.2.2^2*density p.2.1)
      (b, chartG (l-center b 1),u/Real.sqrt b) := by
  let H := u^2/2+V b 1 l
  let e := H/b + center b 1
  let Q := chartG (l-center b 1)
  let y := u/Real.sqrt b
  let R := Real.sqrt (Q^2+y^2)
  have hR : R^2=Q^2+y^2 := Real.sq_sqrt (by positivity)
  have hpot := (scaling b 1 hb zero_lt_one).1 (l-center b 1)
  rw [sub_add_cancel] at hpot
  have he : R^2=2*e-1 := by
    rw [hR]
    dsimp [Q,y,e,H]
    rw [chart_square,hpot,div_pow,Real.sq_sqrt hb.le]
    field_simp; ring
  have t := on_ray b Q y R (Real.sqrt_nonneg _) hR
  obtain ⟨t,ht⟩ := t
  change area b 1 H = Real.sqrt b*circleMean _ (b,Q,y)
  rw [(scaling b 1 hb zero_lt_one).2.2 H,←ht,circleMean_rotate]
  exact congrArg (Real.sqrt b * ·) (ray b e R (Real.sqrt_nonneg _) he)

end EoS.R3.Action

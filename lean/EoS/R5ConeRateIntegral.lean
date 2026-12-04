module
public import EoS.R5ConeDriftFields
public import EoS.R5ConePrefixPosition

/-! Goal: compare the drift rate on a controlled physical prefix with its
central-flow integral. Progress: signed-independent regular coefficient
and local quadrature. Next: propagate the corrected action. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Confinement
open Flat (Vec Pt)
open ConeAction.Pair ConeMetric.Fields
open Set MeasureTheory
open scoped ContDiff
variable {m q : ℕ}

/-- The log-slope transport and the contribution from the tilt Hessian
cancel two identical derivatives in the expression for the physical rate. -/
theorem reduced_rate (D : Data m q) {y : Vec m} (hy : y∈regular D) :
    kappa D y = 2*b D y*((a D y)^2+2*(raw D y 0 0 .cubic))+a D y*beta D y := by
  rw [←drift_eq D hy 0 0]
  change R4.Action.rate (a D y) (lam D y) (hessTilt D y) _ (b D y)+adot D y/a D y = _
  unfold R4.Action.rate hessTilt
  ring

theorem rate_bounds (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ regular D) :
    ∃ (L : NNReal) (M : ℝ), 0<M ∧ LipschitzOnWith L (kappa D) K ∧
      ∀ y∈K, |kappa D y|≤M := by
  let f (z : Vec m) := 2*b D z*((a D z)^2+2*(raw D z 0 0 .cubic))+a D z*beta D z
  have sm (y : Vec m) (hy : y∈K) : ContDiffAt ℝ ∞ f y := by
    obtain ⟨sraw,sβ⟩ := slow_smooth D (sub hy) 0 0
    have sa := (scales_smooth D (sub hy)).1
    have sb := (scales_smooth D (sub hy)).2.1
    have sc := contDiffAt_pi.mp sraw Slot.cubic
    exact ((contDiffAt_const.mul sb).mul ((sa.pow 2).add (contDiffAt_const.mul sc))).add (sa.mul sβ)
  obtain ⟨L,lf⟩ : ∃ L, LipschitzOnWith L f K := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
    intro y hy
    obtain ⟨J,U,mem,lip⟩ := ((sm y hy).of_le (by simp : (1:WithTop ℕ∞)≤∞)).exists_lipschitzOnWith
    exact ⟨J,U,mem_nhdsWithin_of_mem_nhds mem,lip⟩
  have lk : LipschitzOnWith L (kappa D) K := by
    intro x hx y hy
    rw [reduced_rate D (sub hx),reduced_rate D (sub hy)]
    exact lf hx hy
  obtain ⟨J,hJ⟩ := hk.bddAbove_image lk.continuousOn.abs
  exact ⟨L,max 1 J,zero_lt_one.trans_le (le_max_left ..),lk,fun y hy => (hJ (mem_image_of_mem _ hy)).trans (le_max_right ..)⟩

/-- Left-endpoint quadrature at a displaced physical base point. Both the
offset error and the variation along the finite flow interval are explicit. -/
theorem rate_quadrature (D : Data m q) {T : ℝ} {Y : ℝ → Vec m} {K : Set (Vec m)}
    (inK : ∀ t∈Icc 0 T, Y t∈K) {L V : NNReal} (rateLip : LipschitzOnWith L (kappa D) K)
    (speed : LipschitzOnWith V Y (Icc 0 T)) {y : Vec m} (hy : y∈K)
    {t h : ℝ} (ht : 0≤t) (hh : 0≤h) (hend : t+h≤T) :
    |(∫ u in t..(t+h), kappa D (Y u))-h*kappa D y| ≤
      (L:ℝ)*(‖y-Y t‖+(V:ℝ)*h)*h := by
  let f (u : ℝ) := kappa D (Y u)
  have incl : Icc t (t+h) ⊆ Icc 0 T := Icc_subset_Icc ht hend
  have le : t≤t+h := by linarith
  have ti := incl (left_mem_Icc.mpr le)
  have ci : ContinuousOn f (Icc 0 T) := rateLip.continuousOn.comp speed.continuousOn inK
  have fin : IntervalIntegrable f volume t (t+h) := (ci.mono incl).intervalIntegrable_of_Icc le
  have e := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun u => f u-kappa D y) (a:=t) (b:=t+h) (C:=(L:ℝ)*(‖y-Y t‖+(V:ℝ)*h)) (by
      intro u hu
      rw [uIoc_of_le le] at hu
      have iu : u∈Icc 0 T := incl ⟨hu.1.le,hu.2⟩
      have sy := speed.norm_sub_le iu ti
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.1.le)] at sy
      have kl := rateLip.norm_sub_le (inK u iu) hy
      have d := norm_sub_le_norm_sub_add_norm_sub (Y u) (Y t) y
      rw [norm_sub_rev (Y t) y] at d
      apply kl.trans
      apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
      nlinarith only [d,sy,mul_le_mul_of_nonneg_left (show u-t≤h by linarith [hu.2]) V.coe_nonneg])
  rw [intervalIntegral.integral_sub fin intervalIntegrable_const,intervalIntegral.integral_const,
    add_sub_cancel_left,smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg hh] at e
  exact e

#print axioms reduced_rate
#print axioms rate_bounds
#print axioms rate_quadrature
end EoS.R5.Cone.Confinement

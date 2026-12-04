module

public import EoS.R3ChartStatement
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
namespace EoS.R3.Action
open scoped ContDiff

private def slope₂ := dslope (dslope W 0) 0

private theorem wder (x : ℝ) : HasDerivAt W (Real.exp (2*x)-1) x := by
  convert ((((hasDerivAt_id x).const_mul 2).exp.div_const 2).sub (hasDerivAt_id x)) using 1
  · rfl
  · simp

private theorem smoothD : ContDiff ℝ ∞ slope₂ := by
  apply AnalyticOnNhd.contDiff
  intro x _
  have h : AnalyticAt ℝ W x := by unfold W; fun_prop
  exact (h.dslope 0).dslope 0

private theorem shape (x : ℝ) : x^2*slope₂ x = W x-1/2 := by
  have h := sub_smul_dslope (dslope W 0) 0 x
  have h' := sub_smul_dslope W 0 x
  simp only [sub_zero,smul_eq_mul,dslope_same,(wder 0).deriv] at h h'
  norm_num [W] at h h'
  dsimp only [slope₂,W]
  linear_combination x*h + h'

private theorem slope_zero : slope₂ 0 = 1 := by
  let D := slope₂
  have dD (x : ℝ) := (smoothD.differentiable (by simp) x).hasDerivAt
  have first (x : ℝ) : 2*x*D x + x^2*deriv D x = Real.exp (2*x)-1 := by
    have H := ((hasDerivAt_id x).pow 2).mul (dD x)
    change HasDerivAt (fun y => y^2*D y) _ x at H
    rw [show (fun y => y^2*D y) = (fun y => W y-1/2) from funext shape] at H
    simpa [D] using H.unique ((wder x).sub_const (1/2))
  have dd := (contDiff_infty_iff_deriv.mp smoothD).2.differentiable (by simp) (0:ℝ)
  have L := ((((hasDerivAt_id (0:ℝ)).const_mul 2).mul (dD 0)).add
    (((hasDerivAt_id (0:ℝ)).pow 2).mul dd.hasDerivAt))
  change HasDerivAt (fun x => 2*x*D x+x^2*deriv D x) _ 0 at L
  rw [funext first] at L
  have R := (((hasDerivAt_id (0:ℝ)).const_mul 2).exp).sub_const 1
  have := L.unique R
  norm_num [D] at this
  linarith

private theorem posD (x : ℝ) : 0 < slope₂ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [slope_zero]; norm_num
  have hh := Real.add_one_lt_exp (show 2*x ≠ 0 by positivity)
  have h := shape x
  unfold W at h
  exact pos_of_mul_pos_right (show 0 < x^2*slope₂ x by linarith) (sq_nonneg _)

theorem chart : ChartStatement := by
  let g (x : ℝ) := x*Real.sqrt (2*slope₂ x)
  have hs : ContDiff ℝ ∞ g :=
    contDiff_id.mul ((contDiff_const.mul smoothD).sqrt (fun x => by positivity [posD x]))
  have h0 : g 0 = 0 := by simp [g]
  have hsq x : g x^2 = 2*(W x-1/2) := by
    dsimp [g]; rw [mul_pow,Real.sq_sqrt (by positivity [posD x])]
    linarith only [shape x]
  have hdz : deriv g 0 = Real.sqrt 2 := by
    have d := (((contDiff_const (c:=(2:ℝ))).mul smoothD).sqrt
      (fun x => by positivity [posD x])).differentiable (by simp) (0:ℝ)
    have H := (hasDerivAt_id (0:ℝ)).mul d.hasDerivAt
    change HasDerivAt g _ 0 at H
    simpa [slope_zero] using H.deriv
  have hd x : 0 < deriv g x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hneg : g x < 0 := mul_neg_of_neg_of_pos hx (Real.sqrt_pos.mpr (by positivity [posD x]))
      have f := ((hs.differentiable (by simp) x).hasDerivAt.pow 2)
      change HasDerivAt (fun v => g v^2) _ x at f
      rw [funext hsq] at f
      have hh := f.unique (((wder x).sub_const (1/2)).const_mul 2)
      simp at hh
      have em := Real.exp_lt_one_iff.mpr (by linarith : 2*x < 0)
      by_contra! h
      nlinarith only [hh,mul_nonneg_of_nonpos_of_nonpos hneg.le h,em]
    · rw [hdz]; positivity
    · have hp : 0 < g x := mul_pos hx (Real.sqrt_pos.mpr (by positivity [posD x]))
      have f := ((hs.differentiable (by simp) x).hasDerivAt.pow 2)
      change HasDerivAt (fun v => g v^2) _ x at f
      rw [funext hsq] at f
      have hh := f.unique (((wder x).sub_const (1/2)).const_mul 2)
      simp at hh
      have em := Real.one_lt_exp_iff.mpr (by linarith : 0 < 2*x)
      by_contra! h
      nlinarith only [hh,mul_nonpos_of_nonneg_of_nonpos hp.le h,em]
  have mono := strictMono_of_deriv_pos hd
  refine ⟨g,hs,h0,hsq,hd,⟨mono.injective,?_⟩,hdz⟩
  intro y
  let R := y^2+2
  have hR : 0 < R := by dsimp [R]; positivity
  have hgp : 0 ≤ g R := h0 ▸ mono.monotone hR.le
  have hgn : g (-R) ≤ 0 := h0 ▸ mono.monotone (by linarith)
  have lo : g (-R) ≤ y := by
    have h := hsq (-R)
    unfold W at h
    dsimp [R] at h hgn
    by_contra! hgt
    nlinarith only [h, Real.exp_pos (2*(-(y^2+2))), sq_nonneg y,
      mul_nonneg (show 0 ≤ g (-(y^2+2))-y by exact sub_nonneg.mpr hgt.le) (show 0 ≤ -(g (-(y^2+2)) + y) by linarith)]
  have hi : y ≤ g R := by
    have h := hsq R
    have hbase := Real.add_one_le_exp R
    have hex := pow_le_pow_left₀ (by linarith : 0 ≤ R+1) hbase 2
    unfold W at h
    rw [show 2*R=R+R by ring,Real.exp_add] at h
    by_contra! hn
    have pos := mul_nonneg (sub_nonneg.mpr hn.le) (show 0 ≤ y+g R by linarith)
    dsimp [R] at *
    nlinarith only [hex,h,pos,sq_nonneg (y^2),sq_nonneg y]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show -R ≤ R by linarith) hs.continuous.continuousOn (show y ∈ Set.Icc (g (-R)) (g R) from ⟨lo,hi⟩)
  exact ⟨x,hx⟩

end EoS.R3.Action

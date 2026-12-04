module

public import EoS.R3Chart

@[expose] public section
noncomputable section
namespace EoS.R3.Action
open scoped ContDiff

def chartG : ℝ → ℝ := Classical.choose chart
theorem specG : ContDiff ℝ ∞ chartG ∧ chartG 0 = 0 ∧
    (∀ w, chartG w ^ 2 = 2*(W w-1/2)) ∧ (∀ w, 0 < deriv chartG w) ∧
    Function.Bijective chartG ∧ deriv chartG 0 = Real.sqrt 2 := Classical.choose_spec chart

theorem chart_smooth : ContDiff ℝ ∞ chartG := specG.1
theorem chart_square (w : ℝ) : chartG w^2 = 2*(W w-1/2) := specG.2.2.1 w
theorem chart_deriv_pos (w : ℝ) : 0 < deriv chartG w := specG.2.2.2.1 w
theorem chart_mono : StrictMono chartG := strictMono_of_deriv_pos chart_deriv_pos

def chartHomeo : ℝ ≃ₜ ℝ :=
  (chart_mono.orderIsoOfSurjective chartG specG.2.2.2.2.1.surjective).toHomeomorph

def chartInv : ℝ → ℝ := chartHomeo.symm
theorem chart_right (q : ℝ) : chartG (chartInv q) = q := chartHomeo.apply_symm_apply q
theorem chart_left (w : ℝ) : chartInv (chartG w) = w := chartHomeo.symm_apply_apply w

theorem chart_inv_smooth : ContDiff ℝ ∞ chartInv :=
  chartHomeo.contDiff_symm_deriv (fun w => (chart_deriv_pos w).ne')
    (fun w => (chart_smooth.differentiable (by simp) w).hasDerivAt) chart_smooth

def density := deriv chartInv
theorem density_smooth : ContDiff ℝ ∞ density := (contDiff_infty_iff_deriv.mp chart_inv_smooth).2

theorem density_recip (w : ℝ) : density (chartG w)*deriv chartG w = 1 := by
  have H := ((chart_inv_smooth.differentiable (by simp) (chartG w)).hasDerivAt).comp w
    (chart_smooth.differentiable (by simp) w).hasDerivAt
  change HasDerivAt (fun v => chartInv (chartG v)) _ w at H
  simp_rw [chart_left] at H
  exact H.unique (hasDerivAt_id w)

theorem density_pos (q : ℝ) : 0 < density q := by
  have h := density_recip (chartInv q)
  rw [chart_right] at h
  exact pos_of_mul_pos_left (h ▸ zero_lt_one) (chart_deriv_pos _).le

theorem chart_force (w : ℝ) : density (chartG w)*(Real.exp (2*w)-1)=chartG w := by
  have h := (chart_smooth.differentiable (by simp) w).hasDerivAt.pow 2
  change HasDerivAt (fun x => chartG x^2) _ w at h
  rw [funext chart_square] at h
  have dh := ((((hasDerivAt_id w).const_mul 2).exp.div_const 2).sub (hasDerivAt_id w)).sub_const (1/2)
  have he := h.unique (dh.const_mul 2)
  simp at he
  have hh : chartG w*deriv chartG w=Real.exp (2*w)-1 := by linarith
  rw [←hh,←mul_assoc]
  linarith only [congrArg (· * chartG w) (density_recip w)]

end EoS.R3.Action

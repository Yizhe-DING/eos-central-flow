module

public import EoS.TwoModeVariationStatement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace EoS.TwoMode

private theorem db_growing (t : ℝ) : HasDerivAt growingB (Real.exp (t^2)) t := by
  have hc : Continuous (fun t : ℝ => Real.exp (t^2)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem axis_variation : AxisVariationStatement := by
  have hrsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, by simpa using (db_growing 0).deriv⟩
  · intro t e
    have d (i : Fin 5) : HasDerivAt (fun r : ℝ => axisState t i + r*e i) (e i) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).mul_const (e i)).const_add (axisState t i))
    constructor
    · convert ((d 3).mul (d 0)).add ((d 4).mul (d 1)) using 1
      · funext r; rfl
      · simp [axisState]; ring
    · convert ((d 0).mul (d 1)).neg using 1
      · funext r; rfl
      · simp [axisState]
  · intro b v ode
    have eqb : deriv b = fun t => Real.sqrt 2*v t+2*t*b t := funext (fun t => (ode t).1.deriv)
    have dd (t : ℝ) : HasDerivAt (deriv b) (2*t*deriv b t) t := by
      rw [eqb]
      convert ((ode t).2.const_mul (Real.sqrt 2)).add
        ((((hasDerivAt_id t).const_mul 2)).mul (ode t).1) using 1
      · funext s; rfl
      · simp only [id_eq, mul_one]
        nlinarith only [congrArg (fun r : ℝ => r*b t) hrsq]
    have dfactor (t : ℝ) : HasDerivAt (fun s => deriv b s * Real.exp (-(s^2))) 0 t := by
      convert (dd t).mul (((hasDerivAt_id t).pow 2).neg.exp) using 1
      · funext s; rfl
      · simp [Pi.pow_apply, Pi.neg_apply]; ring
    have factor (t : ℝ) : deriv b t = deriv b 0 * Real.exp (t^2) := by
      have hh := is_const_of_deriv_eq_zero (fun s => (dfactor s).differentiableAt)
        (fun s => (dfactor s).deriv) t 0
      simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, Real.exp_zero, mul_one, Real.exp_neg] at hh
      exact (div_eq_iff (Real.exp_pos _).ne').1 (by simpa only [div_eq_mul_inv] using hh)
    have dline (t : ℝ) : HasDerivAt (fun s => b s - deriv b 0*growingB s) 0 t := by
      convert (ode t).1.sub ((db_growing t).const_mul (deriv b 0)) using 1
      rw [← (ode t).1.deriv, factor]; ring
    intro t
    refine ⟨factor t, ?_⟩
    have hh := is_const_of_deriv_eq_zero (fun s => (dline s).differentiableAt)
      (fun s => (dline s).deriv) t 0
    simp [growingB] at hh ⊢
    linarith
  · intro t
    constructor
    · convert db_growing t using 1
      unfold growingV
      field_simp
      ring
    · unfold growingV
      convert (((((hasDerivAt_id t).pow 2).exp).sub
        (((hasDerivAt_id t).const_mul 2).mul (db_growing t))).div_const (Real.sqrt 2)) using 1
      · funext r; rfl
      · simp [Pi.pow_apply]
        field_simp
        nlinarith only [congrArg (fun r : ℝ => r*growingB t) hrsq]

end EoS.TwoMode

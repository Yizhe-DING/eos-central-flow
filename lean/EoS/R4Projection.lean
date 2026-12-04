module

public import EoS.R4ScaledCalculus
public import EoS.R3AreaCoercive

@[expose] public section
noncomputable section
namespace EoS.R4
open Set MeasureTheory
open scoped ContDiff
open EoS.R3.Action

/-- Smooth mean normal slope, including on the critical sheet. -/
def meanSlope (D : Data) (y : Plane) :=
  ∫ w in (0:ℝ)..1, pr D.s (w*y.1,y.2)

theorem mean_smooth (D : Data) : ContDiff ℝ ∞ (meanSlope D) := by
  have sm := pr_smooth D.smoothS
  have H : ContDiff ℝ ∞ (fun w : Plane × ℝ => pr D.s (w.2*w.1.1,w.1.2)) := by fun_prop
  exact H.parametric_intervalIntegral

theorem mean_sheet (D : Data) (z : ℝ) : meanSlope D (0,z)=slope D z := by
  simp [meanSlope,slope_pr]

theorem mean_identity (D : Data) (r z : ℝ) : r*meanSlope D (r,z)=D.s (r,z)-2 := by
  have dv (w : ℝ) : HasDerivAt (fun v => D.s (v*r,z)) (r*pr D.s (w*r,z)) w := by
    convert (dr_line (D.smoothS.differentiable (by simp)) (w*r) z).comp w
      ((hasDerivAt_id w).mul_const r) using 1
    · rfl
    · simp; ring
  have smooth := pr_smooth D.smoothS
  have cont : Continuous (fun w => r*pr D.s (w*r,z)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => dv w)
    (cont.intervalIntegrable (0:ℝ) 1)
  simpa [intervalIntegral.integral_const_mul,meanSlope,D.sheet] using h

/-- Pull a phase ellipse back to the fixed (b=d=1) well. -/
theorem area_universal {b d : ℝ} (hb : 0<b) (hd : 0<d) (l u : ℝ) :
    area b d (u^2/2+V b d l) =
    Real.sqrt b * envF 1 (l-center b d+center 1 1) (u/Real.sqrt b) := by
  let m := l-center b d
  have v := (scaling b d hb hd).1 m
  have v1 := (scaling 1 1 zero_lt_one zero_lt_one).1 m
  have eqn : m+center b d=l := sub_add_cancel _ _
  rw [eqn] at v
  unfold envF
  rw [(scaling b d hb hd).2.2,(scaling 1 1 zero_lt_one zero_lt_one).2.2]
  rw [Real.sqrt_one,one_mul,v,v1]
  congr 2
  rw [div_pow, Real.sq_sqrt hb.le]; field_simp; ring

theorem area_normalize {a b : ℝ} (ha : 0<a) (hb : 0<b) (l u : ℝ) :
    area (a^2*b) (a^2) (u^2/2+V (a^2*b) (a^2) l) =
      a*envF b l (u/a) := by
  have hc : center (a^2*b) (a^2)=center b 1 := by
    unfold R3.Action.center; congr 2; field_simp
  have E := area_universal hb zero_lt_one l (u/a)
  change envF b l (u/a) = _ at E
  rw [E,area_universal (mul_pos (sq_pos_of_pos ha) hb) (sq_pos_of_pos ha), hc,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,←mul_assoc]
  congr 2
  field_simp

def measured (D : Data) (t : ℝ) (p : Phase) :=
  let v := meanSlope D (t*p.2.2,p.1)*p.2.2/slope D p.1
  slope D p.1 * envF (beta D p.1) (Real.log p.2.1) v

theorem measured_smooth (D : Data) :
    ContDiffOn ℝ ∞ (fun w : ℝ × Phase => measured D w.1 w.2)
      {w | w.2 ∈ omega D} := by
  let f (w : ℝ × Phase) : Phase :=
    (w.2.1,w.2.2.1,meanSlope D (w.1*w.2.2.2,w.2.1)*w.2.2.2/slope D w.2.1)
  have m := mean_smooth D
  have h : ContDiff ℝ ∞ f := by unfold f; fun_prop (disch := intros; exact (slope_pos D _).ne')
  exact (frozen_smooth D).comp h.contDiffOn (fun _ hw => hw)

theorem measured_zero (D : Data) (p : Phase) : measured D 0 p=frozen D p := by
  unfold measured frozen
  rw [zero_mul,mean_sheet,mul_div_cancel_left₀ _ (slope_pos D _).ne']

theorem measured_eq (D : Data) (t : ℝ) (ht : 0<t) (p : Phase) (hp : 0<beta D p.1) :
    physical D (t^2) (unpack t p)=measured D t p := by
  have ha := slope_pos D p.1
  have h : -slope D p.1*normalH D p.1=(slope D p.1)^2*beta D p.1 := by
    unfold beta; field_simp
  simp only [physical,unpack,Real.sqrt_sq ht.le,abs_mul,abs_of_pos ht,
    mul_div_cancel_left₀ _ ht.ne',Real.log_abs,h,area_normalize ha hp]
  unfold measured
  rw [←mean_identity]; congr 2; field_simp

theorem seed_smooth (D : Data) {z : ℝ} (hz : 0<beta D z) :
    Continuous (fun E : ℝ => physical D 1 ⟨Real.exp (-E),0,z⟩) := by
  let p (E : ℝ) : Phase := (z,Real.exp (-E),0)
  have h (E : ℝ) : physical D 1 ⟨Real.exp (-E),0,z⟩=frozen D (p E) := by
    have H := measured_eq D 1 zero_lt_one (p E) hz
    simpa [measured,unpack,frozen,p] using H
  simp_rw [h]
  exact ((frozen_smooth D).continuousOn.comp_continuous (by unfold p; fun_prop)
    (fun E => ⟨hz,(Real.exp_pos _).ne'⟩))

end EoS.R4

module

public import EoS.R4CycleDivision

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Division
open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {Y Z X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The parameter derivative averaged over the oriented segment from 0 to t.
This is definitionally the same quotient used in R4's local division lemma. -/
abbrev quotient (f : ℝ × Y → Z) := R4.Capture.divide f

theorem quotient_zero (f : ℝ × Y → Z) (y : Y) :
    quotient f (0,y) = fderiv ℝ f (0,y) (1,0) := R4.Capture.divide_zero f y

/-- Smooth germs along the zero section can be divided without shrinking the
statement to finite order. Each finite derivative uses its own neighborhood. -/
theorem quotient_smoothAt {f : ℝ × Y → Z} {c : Y} (hf : ContDiffAt ℝ ∞ f (0,c)) :
    ContDiffAt ℝ ∞ (quotient f) (0,c) := by
  exact contDiffAt_infty.mpr (fun n => (R4.Capture.divide_smooth n
    (hf.of_le (by simp))).1)

theorem factor_eventually {f : ℝ × Y → Z} {c : Y} (hf : ContDiffAt ℝ ∞ f (0,c)) :
    ∀ᶠ p in 𝓝 ((0:ℝ),c), f p - f (0,p.2) = p.1 • quotient f p := by
  filter_upwards [(R4.Capture.divide_smooth 0 (hf.of_le (by simp))).2] with p hp
  rw [hp]; abel

omit [CompleteSpace Z] in
/-- This open-domain form also applies away from t=0 when each radial segment
stays inside the open tube. -/
theorem quotient_smoothOn {f : ℝ × Y → Z} {U : Set (ℝ × Y)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U)
    (segments : ∀ p ∈ U, ∀ s ∈ uIcc (0:ℝ) 1, (s*p.1,p.2) ∈ U) :
    ContDiffOn ℝ ∞ (quotient f) U := by
  have hd : ContDiffOn ℝ ∞ (R4.Capture.timeD f) U :=
    (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hi : ContDiffOn ℝ ∞ (fun z : (ℝ × Y) × ℝ => R4.Capture.timeD f (z.2*z.1.1,z.1.2))
      (U ×ˢ uIcc (0:ℝ) 1) := hd.comp (by fun_prop) (fun z hz => segments _ hz.1 _ hz.2)
  exact ContDiffOn.parametric_intervalIntegral (μ:=volume)
    (f:=fun (p : ℝ × Y) s => R4.Capture.timeD f (s*p.1,p.2)) hU hi

omit [CompleteSpace Z] in
theorem quotient_smooth {f : ℝ × Y → Z} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (quotient f) :=
  contDiffOn_univ.mp (quotient_smoothOn isOpen_univ hf.contDiffOn (by simp))

/-- Factor at any specified segment contained in the smooth domain. The set
itself does not have to be star-shaped. -/
theorem factor_on {f : ℝ × Y → Z} {U : Set (ℝ × Y)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (t : ℝ) (y : Y)
    (hseg : ∀ s ∈ uIcc (0:ℝ) 1, (s*t,y) ∈ U) :
    f (t,y) - f (0,y) = t • quotient f (t,y) := by
  have hd : ContDiffOn ℝ ∞ (R4.Capture.timeD f) U :=
    (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have line (s : ℝ) (hs : s ∈ uIcc 0 1) : HasDerivAt (fun v => f (v*t,y))
      (t • R4.Capture.timeD f (s*t,y)) s := by
    have H := (hf.contDiffAt (hU.mem_nhds (hseg s hs))).differentiableAt (by simp)
    have d := H.hasFDerivAt.comp_hasDerivAt (f:=fun v : ℝ => (v*t,y)) s
      (((hasDerivAt_id s).mul_const t).prodMk (hasDerivAt_const s y))
    simpa [Function.comp_def,R4.Capture.timeD,←map_smul] using d
  have cc : ContinuousOn (fun s => R4.Capture.timeD f (s*t,y)) (uIcc 0 1) :=
    hd.continuousOn.comp (by fun_prop) hseg
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt line (cc.const_smul t).intervalIntegrable
  rw [intervalIntegral.integral_smul] at ft
  simpa [quotient,R4.Capture.divide] using ft.symm

theorem factor {f : ℝ × Y → Z} (hf : ContDiff ℝ ∞ f) (t : ℝ) (y : Y) :
    f (t,y)-f (0,y) = t • quotient f (t,y) :=
  factor_on isOpen_univ hf.contDiffOn t y (by simp)

/-- A secant of f on a vector segment, valued in continuous linear maps. -/
def secant (f : X → Z) (p : X × X) : X →L[ℝ] Z :=
  ∫ s in (0:ℝ)..1, fderiv ℝ f (p.1+s • (p.2-p.1))

omit [CompleteSpace Z] in
theorem secant_smooth {f : X → Z} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (secant f) := by
  have hh : ContDiff ℝ ∞ (fun z : (X × X) × ℝ =>
      fderiv ℝ f (z.1.1+z.2 • (z.1.2-z.1.1))) := (hf.fderiv_right (by simp)).comp (by fun_prop)
  exact hh.parametric_intervalIntegral

theorem secant_diag (f : X → Z) (x : X) : secant f (x,x) = fderiv ℝ f x := by simp [secant]

theorem secant_factor {f : X → Z} (hf : ContDiff ℝ ∞ f) (x y : X) :
    f y - f x = secant f (x,y) (y-x) := by
  let line := fun s : ℝ => x+s • (y-x)
  have hd (s : ℝ) : HasDerivAt line (y-x) s := by
    simpa [line] using (((hasDerivAt_id s).smul_const (y-x)).const_add x)
  have chain (s : ℝ) (_ : s ∈ uIcc 0 1) : HasDerivAt (f ∘ line) (fderiv ℝ f (line s) (y-x)) s :=
    ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt _ (hd s)
  have cc : Continuous (fun s => fderiv ℝ f (line s)) :=
    (hf.continuous_fderiv (by simp)).comp (by unfold line; fun_prop)
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt chain ((cc.clm_apply (continuous_const (y := y-x))).intervalIntegrable 0 1)
  rw [secant,ContinuousLinearMap.intervalIntegral_apply (cc.intervalIntegrable 0 1)]
  simpa [line,Function.comp_def] using ft.symm

/-- The order-n remainder is obtained by repeatedly removing the value at zero
and dividing by the scalar parameter. -/
def remainder (f : ℝ × Y → Z) : ℕ → ℝ × Y → Z
  | 0 => f
  | n+1 => quotient (remainder f n)

omit [CompleteSpace Z] in
theorem remainder_smooth {f : ℝ × Y → Z} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (remainder f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact quotient_smooth ih

/-- Exact, joint finite division at every order, with a smooth final remainder. -/
theorem finite_factor {f : ℝ × Y → Z} (hf : ContDiff ℝ ∞ f) (n : ℕ) (t : ℝ) (y : Y) :
    f (t,y) = (∑ j ∈ Finset.range n, t^j • remainder f j (0,y)) + t^n • remainder f n (t,y) := by
  induction n with
  | zero => simp [remainder]
  | succ n ih =>
    have step := sub_eq_iff_eq_add.mp (factor (remainder_smooth hf n) t y)
    calc
      f (t,y) = _ := ih
      _ = _ := by
        rw [step,smul_add,smul_smul,Finset.sum_range_succ,pow_succ]
        rw [show remainder f (n+1) = quotient (remainder f n) from rfl]
        abel

#print axioms quotient_smooth
#print axioms quotient_zero
#print axioms factor
#print axioms quotient_smoothAt
#print axioms factor_eventually
#print axioms quotient_smoothOn
#print axioms factor_on
#print axioms secant_smooth
#print axioms secant_diag
#print axioms secant_factor
#print axioms remainder_smooth
#print axioms finite_factor

end EoS.R5.Flat.Division

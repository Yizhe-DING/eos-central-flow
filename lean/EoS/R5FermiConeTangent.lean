module
public import EoS.R5FermiGaugeMap
import Mathlib.Analysis.Calculus.MeanValue

/-! R5-04, §3. Test the isotropic fiber derivative on the actual entrance
segment of the rotating eigenframe, and verify the split derivative estimate
and its two-step cost for the connection term. -/
@[expose] public section
noncomputable section

namespace EoS.R5.FermiGauge.Model

open Flat (Pt)
open Flat.Witness (vec2)

def connection (u x w : ℝ) : ℝ := (1-FermiGauge.sharp u)*x*w

/-- Component of the difference of the *complete* physical and chart steps. -/
theorem connection_eq (ε : ℝ) (p : Pt 2 1) :
    (remainder ε p).1 1 = connection (p.1 0) (p.2 0) (p.2 1) := by
  change (step ε p).1 1 - (Flat.gd data ε p).1 1 = _
  rw [chart_y_step]
  have cy (u y x w : ℝ) : chartY ε u y x w = y+ε := by
    unfold chartY pull
    simp (disch := fun_prop) [deriv_fun_add,deriv_fun_mul]
  have h := connection_remainder ε (p.1 0) (p.1 1) (p.2 0) (p.2 1)
  rwa [cy] at h

/-- Every point of the stable segment used in the mean value argument
is itself allowed as an entrance for the very same flow and seed depth. -/
theorem entrance_segment {t w K : ℝ} (ht : 0<t) (hK : 1≤K)
    (hw : w∈Set.Icc (-(t^2)) (t^2)) :
    Flat.Entry data 1 (t^2) 0 (center 0) (seed t w) ∧ |w|≤K*(t^2+t^2) := by
  have hw' : |w| ≤ t^2 := abs_le.mpr hw
  refine ⟨entry ht hw',hw'.trans ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg t)]

theorem stable_deriv_at_seed (t w : ℝ) :
    deriv (fun v => (remainder (t^2) (seed t v)).1 1) w = -t := by
  simp_rw [remainder_y]
  exact ((hasDerivAt_id w).const_mul (-t)).deriv.trans (mul_one _)

/-- Even a fit tested only at the two endpoints fails every isotropic
O(λ) derivative bound on the intervening reachable segment. -/
theorem no_isotropic_entrance_fit (r C : ℝ) (hr : 0<r) (hC : 0<C) :
    ¬ ∃ d : ℝ → ℝ → ℝ, ∀ t : ℝ, 0<t → t<r →
      (∀ w∈Set.Icc (-(t^2)) (t^2), DifferentiableAt ℝ (d t) w ∧
        |deriv (d t) w| ≤ C*(t^2+t^2)) ∧
      (∀ w : ℝ, w=t^2 ∨ w= -(t^2) →
        d t w = (remainder (t^2) (seed t w)).1 1) := by
  rintro ⟨d,test⟩
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hr (show 0<1/(2*C) by positivity))
  obtain ⟨htr,htC⟩ := lt_min_iff.mp ht'
  obtain ⟨bounds,fit⟩ := test t ht htr
  have order : -(t^2) ≤ t^2 := by linarith [sq_nonneg t]
  have bound := (convex_Icc (-(t^2)) (t^2)).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (bounds w hw).1) (fun w hw => (bounds w hw).2)
    (Set.left_mem_Icc.mpr order) (Set.right_mem_Icc.mpr order)
  rw [fit _ (Or.inl rfl),fit _ (Or.inr rfl),remainder_y,remainder_y] at bound
  simp only [Real.norm_eq_abs, sub_neg_eq_add, mul_neg] at bound
  have small := (lt_div_iff₀ (show 0<2*C by positivity)).mp htC
  have scale : 0 < 2*t^3 := by positivity
  have rhs : |t^2+t^2| = t^2+t^2 := abs_of_nonneg (by positivity)
  rw [rhs] at bound
  nlinarith [mul_lt_mul_of_pos_right small scale, neg_abs_le (-t*t^2 + -t*t^2)]

/-- Critical and stable derivatives have different weights. Locally in the
base, the base derivative has weight λ^(3/2), including along w=0. -/
theorem connection_split_bounds {u x w ε K : ℝ}
    (hu : |u| ≤ 1) (hε : 0≤ε) (hw : |w| ≤ K*(ε+x^2)) :
    let weight := ε+x^2
    let δ := Real.sqrt weight
    |connection u x w| ≤ 3*K*weight*δ ∧
    connection u x w + connection u (-x) w = 0 ∧
    |deriv (fun z => connection u z w) x| ≤ 3*K*weight ∧
    |deriv (fun z => connection u x z) w| ≤ 3*δ ∧
    |deriv (fun z => connection z x w) u| ≤ 3*K*weight*δ := by
  let weight := ε+x^2
  let δ := Real.sqrt weight
  have hl : 0 ≤ weight := by dsimp [weight]; positivity
  have hx : |x| ≤ δ := by
    have := Real.sq_sqrt hl
    have hδ := Real.sqrt_nonneg weight
    dsimp [δ,weight] at *
    nlinarith [sq_abs x,abs_nonneg x]
  have hu' := abs_le.mp hu
  have hs : |1-FermiGauge.sharp u| ≤ 3 := by
    unfold FermiGauge.sharp
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hu'.2)
      (show 0≤1+u by linarith),sq_nonneg u]
  have hd : |-(1+2*u)| ≤ 3 := by
    rw [abs_neg]
    apply abs_le.mpr
    constructor <;> linarith
  have poly (a : ℝ) (ha : |a|≤3) :
      |a*x*w| ≤ 3*K*weight*δ := by
    calc
      |a*x*w| = |a| * |x| * |w| := by rw [abs_mul,abs_mul]
      _ ≤ (3*δ)*(K*weight) := mul_le_mul
        (mul_le_mul ha hx (abs_nonneg _) (by norm_num)) hw (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have dx : deriv (fun z => connection u z w) x = (1-FermiGauge.sharp u)*w := by
    unfold connection
    simp (disch := fun_prop) [deriv_fun_mul]
  have dw : deriv (fun z => connection u x z) w = (1-FermiGauge.sharp u)*x := by
    unfold connection
    simp
  have du : deriv (fun z => connection z x w) u = -(1+2*u)*x*w := by
    unfold connection FermiGauge.sharp
    simp (disch := fun_prop) [deriv_fun_mul,deriv_fun_add,deriv_fun_sub]
  refine ⟨poly _ hs, by unfold connection; ring, ?_, ?_, ?_⟩
  · rw [dx,abs_mul]
    exact (mul_le_mul hs hw (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · rw [dw,abs_mul]
    exact mul_le_mul hs hx (abs_nonneg _) (by norm_num)
  · rw [du]
    exact poly _ hd

/-- A stable mismatch of size δ³ and a critical sign mismatch of size δ²
still cost δ⁴. The second summand uses the old stable coordinate as anchor. -/
theorem connection_pair_bound {u x x' w w' δ A B K : ℝ}
    (hu : |1-FermiGauge.sharp u| ≤ 3) (hd : 0≤δ)
    (hw : |w|≤K*δ^2) (hx : |x'|≤δ)
    (hflip : |x+x'|≤A*δ^2) (hstab : |w'-w|≤B*δ^3) :
    |connection u x w + connection u x' w'| ≤ 3*(A*K+B)*δ^4 := by
  have h₁ := mul_le_mul hflip hw (abs_nonneg _)
    ((abs_nonneg _).trans hflip)
  have h₂ := mul_le_mul hx hstab (abs_nonneg _) hd
  calc
    |connection u x w + connection u x' w'| =
        |1-FermiGauge.sharp u| * |(x+x')*w+x'*(w'-w)| := by
          rw [← abs_mul]; congr 1; unfold connection; ring
    _ ≤ 3*(|(x+x')*w|+|x'*(w'-w)|) := mul_le_mul hu (abs_add_le ..) (abs_nonneg _) (by norm_num)
    _ ≤ _ := by
      simp only [abs_mul]
      nlinarith

#print axioms entrance_segment
#print axioms stable_deriv_at_seed
#print axioms no_isotropic_entrance_fit
#print axioms connection_split_bounds
#print axioms connection_pair_bound

end EoS.R5.FermiGauge.Model

module
public import EoS.R5FermiGaugeStatement
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/- Strict differentiability compares equal stable secants through the full
tube and through a pair of legal entrances. The linear part cancels exactly. -/
@[expose] public section
noncomputable section
namespace EoS.R5.GaugeTest
open Filter
open scoped Topology

theorem discrepancy_eq (t w : ℝ) : discrepancy t w = -t*w := by
  unfold discrepancy slice
  simp (disch := fun_prop) [deriv_fun_add,deriv_fun_mul,deriv_fun_sub]
  ring

private abbrev Inputs := ℝ × ℝ × ℝ

/-- Two secants with identical stable displacement must have the same linear
part. This uses only C¹ regularity, and the size bound only at ε=x=0. -/
theorem no_entrance_factor : ¬ EntranceFactor discrepancy := by
  rintro ⟨R,C,r,hC,hr,smooth,axis,fit⟩
  let L := fderiv ℝ R 0
  have strict := smooth.hasStrictFDerivAt_fderiv one_ne_zero
  have near := strict.isLittleO.bound (by norm_num : (0:ℝ) < 1/8)
  obtain ⟨d,hd,ball⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨t,ht,htcap⟩ := exists_between (lt_min (lt_min hr hd)
    (lt_min zero_lt_one (show 0 < 1/(100*C) by positivity)))
  obtain ⟨htr,htd⟩ := lt_min_iff.mp (lt_min_iff.mp htcap).1
  obtain ⟨ht1,htC'⟩ := lt_min_iff.mp (lt_min_iff.mp htcap).2
  have htC := (lt_div_iff₀ (show 0 < 100*C by positivity)).mp htC'
  have ht2 : 0 < t^2 := by positivity
  have h2t : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1.le)]
  let P (a b w : ℝ) : Inputs := (a,b,w)
  have small (a b w : ℝ) (ha : |a| ≤ t) (hb : |b| ≤ t) (hw : |w| ≤ t) :
      ‖P a b w‖ < d := by
    simpa [P,Prod.norm_def,Real.norm_eq_abs] using
      (max_lt (ha.trans_lt htd) (max_lt (hb.trans_lt htd) (hw.trans_lt htd)))
  have sec (a b : ℝ) (ha : |a| ≤ t) (hb : |b| ≤ t) :
      |R (P a b (t^2)) - R (P a b (-t^2)) - L (0,0,2*t^2)| ≤ t^2/4 := by
    have pos := small a b (t^2) ha hb (by simpa [abs_of_pos ht2] using h2t)
    have neg := small a b (-t^2) ha hb (by simpa [abs_of_pos ht2] using h2t)
    have hin : (P a b (t^2),P a b (-t^2)) ∈ Metric.ball ((0,0) : Inputs × Inputs) d := by
      change dist _ (0 : Inputs × Inputs) < d
      rw [dist_zero_right,Prod.norm_def]
      exact max_lt pos neg
    have h := ball hin
    change ‖R (P a b (t^2)) - R (P a b (-t^2)) - L (P a b (t^2)-P a b (-t^2))‖ ≤
      (1/8:ℝ)*‖P a b (t^2)-P a b (-t^2)‖ at h
    have eq : P a b (t^2)-P a b (-t^2) = (0,0,2*t^2) := by
      ext <;> simp [P]; ring
    rw [eq,Real.norm_eq_abs] at h
    have k : 0 ≤ 2*t^2 := by positivity
    simp [Prod.norm_def,Real.norm_eq_abs,max_eq_right k] at h
    linarith
  have innerSec := abs_le.mp (sec 0 0 (by simpa using ht.le) (by simpa using ht.le))
  have outerSec := abs_le.mp (sec (t^2) t (by rwa [abs_of_pos ht2]) (by simp [abs_of_pos ht]))
  have hscaled : C*t^2 ≤ 1/8 := by nlinarith [mul_le_mul_of_nonneg_left h2t hC.le]
  have axisBound (w : ℝ) (hw : |w|=t^2) :
      |R (P 0 0 w)| ≤ t^2/8 := by
    have H := axis w (hw.trans_lt (h2t.trans_lt htr))
    have sq : w^2 = (t^2)^2 := by rw [← hw,sq_abs]
    calc
      _ ≤ C*((t^2)^2) := by simpa [P,sq] using H
      _ = (C*t^2)*t^2 := by ring
      _ ≤ (1/8)*t^2 := mul_le_mul_of_nonneg_right hscaled ht2.le
      _ = _ := by ring
  have fitBound (w : ℝ) (hw : w=t^2 ∨ w= -t^2) :
      |-w - R (P (t^2) t w)| ≤ t^2/8 := by
    have err := fit t ht htr w hw
    rw [discrepancy_eq] at err
    have w2 : w^2 = (t^2)^2 := by rcases hw with rfl | rfl <;> ring
    have normScale : (t^2+t^2+w^2)^2 ≤ (3*t^2)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [w2]
      nlinarith [sq_le_sq' (show -(t:ℝ) ≤ t^2 by linarith) h2t]
    have coeff : 9*C*t ≤ 1/8 := by nlinarith
    apply le_of_mul_le_mul_left (a:=t) _ ht
    calc
      t * |-w - R (P (t^2) t w)| = |-t*w - t*R (t^2,t,w)| := by
        rw [← abs_of_pos ht,← abs_mul,abs_of_pos ht]; congr 1; dsimp [P]; ring
      _ ≤ C*(t^2+t^2+w^2)^2 := err
      _ ≤ C*(3*t^2)^2 := mul_le_mul_of_nonneg_left normScale hC.le
      _ = (9*C*t)*(t*t^2) := by ring
      _ ≤ (1/8)*(t*t^2) := mul_le_mul_of_nonneg_right coeff (by positivity)
      _ = _ := by ring
  have a := abs_le.mp (axisBound (t^2) (abs_of_pos ht2))
  have b := abs_le.mp (axisBound (-t^2) (by simp [abs_of_pos ht2]))
  have p := abs_le.mp (fitBound (t^2) (Or.inl rfl))
  have m := abs_le.mp (fitBound (-t^2) (Or.inr rfl))
  linarith

theorem gaugeObstruction : GaugeObstructionStatement := ⟨discrepancy_eq,no_entrance_factor⟩

#print axioms gaugeObstruction
end EoS.R5.GaugeTest

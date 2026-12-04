module
public import EoS.R5FermiPairStatement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/- Evaluate the connection contribution at two consecutive true Fermi states.
The first stable displacement has the full allowed O(ε) size. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiGauge.Model
open Flat (Pt)
open Flat.Witness (vec2)

private theorem y_defect (ε : ℝ) (p : Pt 2 1) :
    (remainder ε p).1 1 = (1-FermiGauge.sharp (p.1 0))*(p.2 0)*(p.2 1) := by
  change (step ε p).1 1 - (Flat.gd data ε p).1 1 = _
  rw [chart_y_step]
  have cy (u y x w : ℝ) : chartY ε u y x w = y+ε := by
    unfold chartY pull
    simp (disch := fun_prop) [deriv_fun_add,deriv_fun_mul]
  have H := connection_remainder ε (p.1 0) (p.1 1) (p.2 0) (p.2 1)
  rwa [cy] at H

theorem pair_formula (t : ℝ) :
    firstPair t = -t^3 + t^2*Real.cos (t^2-t^3)*Real.sin (t^2-t^3) := by
  have st : step (t^2) (seed t (t^2)) = decode ((0,t^2-t^3),(-t,0)) := by
    change decode (FermiGauge.gd (t^2) 0 0 (toX 0 t (t^2)) (toW 0 t (t^2))) = _
    simp only [toX,toW,Real.cos_zero,Real.sin_zero,one_mul,zero_mul,sub_zero,zero_add]
    rw [gd_entry]
    ring_nf
  dsimp only [firstPair]
  rw [remainder_y, y_defect, st]
  simp [decode,vec2,normalX,normalW,FermiGauge.sharp]
  ring

theorem first_pair_lower {t : ℝ} (ht : 0<t) (ht1 : t ≤ 1/2) : t^3/2 ≤ |firstPair t| := by
  let y := t^2-t^3
  have hy : 0 ≤ y := by dsimp [y]; nlinarith [mul_nonneg (sq_nonneg t) (show 0≤1-t by linarith)]
  have hy' : y ≤ t^2 := by dsimp [y]; linarith [show 0≤t^3 by positivity]
  have s : |Real.sin y| ≤ t^2 := (Real.abs_sin_le_abs.trans (by rwa [abs_of_nonneg hy]))
  have q : Real.cos y * Real.sin y ≤ t^2 := calc
    _ ≤ |Real.cos y * Real.sin y| := le_abs_self _
    _ = _ := abs_mul ..
    _ ≤ 1*t^2 := mul_le_mul (Real.abs_cos_le_one _) s (abs_nonneg _) zero_le_one
    _ = _ := one_mul _
  have bound : firstPair t ≤ -(t^3/2) := by
    rw [pair_formula]
    change -t^3+t^2*Real.cos y*Real.sin y ≤ _
    nlinarith [mul_le_mul_of_nonneg_left q (sq_nonneg t),
      mul_le_mul_of_nonneg_right ht1 (show 0≤t^3 by positivity)]
  linarith [neg_abs_le (firstPair t)]

theorem pair_obstruction : PairStatement := by
  refine ⟨pair_formula,fun _ => first_pair_lower,?_⟩
  intro C r hC hr
  obtain ⟨t,ht,small⟩ := exists_between (lt_min hr (lt_min (by norm_num : (0:ℝ)<1/2)
    (show 0<1/(2*C) by positivity)))
  obtain ⟨htr,hts⟩ := lt_min_iff.mp small
  obtain ⟨ht1,htC⟩ := lt_min_iff.mp hts
  have scaled := (lt_div_iff₀ (show 0<2*C by positivity)).mp htC
  refine ⟨t,ht,htr,entry ht (by simp),lt_of_lt_of_le ?_ (first_pair_lower ht ht1.le)⟩
  nlinarith [mul_lt_mul_of_pos_right scaled (show 0<t^3 by positivity)]

#print axioms pair_obstruction
end EoS.R5.FermiGauge.Model

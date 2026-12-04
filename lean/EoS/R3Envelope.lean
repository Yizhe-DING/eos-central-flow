module

public import EoS.R3Data

@[expose] public section
noncomputable section
namespace EoS.R3
open EoS.Sliding (Point)

theorem coercive {A : ℝ → ℝ} (hA : Good A) {ε S : ℝ} (he : 0 < ε) (hS : 4 ≤ S)
    (p : Point) (hn : p.x ≠ 0) (hr : |p.r| ≤ 1/8)
    (hb : 0 < 1+p.z) (hbS : 1+p.z ≤ S) :
    ε+p.x^2+p.r^2 ≤ 32*S*(power A ε p + 10*S*ε) := by
  have ha := hA.2 p.z
  have hprod : |A p.z*p.r| ≤ 1/4 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ A p.z)]
    exact (mul_le_mul ha.2.1 hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨hal,hau⟩ := abs_le.mp hprod
  have num : p.r^2/4+p.x^2/8 ≤
      p.r^2/2+p.x^2/4-A p.z*p.r*(ε*(1+p.z)-p.x^2/2)/2+
      A p.z*p.r^3/6+(1+p.z)*(ε/8) := by
    nlinarith only [mul_nonneg (sq_nonneg p.r) (show 0 ≤ 1/4+A p.z*p.r by linarith),
      mul_nonneg (sq_nonneg p.x) (show 0 ≤ 1/2+A p.z*p.r by linarith),
      mul_nonneg (mul_nonneg he.le hb.le) (show 0 ≤ 1/4-A p.z*p.r by linarith),sq_nonneg p.r]
  have rat : (p.r^2/4+p.x^2/8)/S ≤
      (p.r^2/2+p.x^2/4-A p.z*p.r*(ε*(1+p.z)-p.x^2/2)/2+
      A p.z*p.r^3/6)/(1+p.z)+ε/8 := by
    refine le_trans (div_le_div_of_nonneg_left (by positivity) hb hbS) ?_
    apply (div_le_iff₀ hb).mpr
    rwa [add_mul, div_mul_cancel₀ _ hb.ne', mul_comm (ε/8)]
  have hs : 0 < S := by linarith
  have hq : 0 < p.x^2/ε := div_pos (sq_pos_of_ne_zero hn) he
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq (by positivity : 0 < 8*S))
  rw [Real.log_div hq.ne' (by positivity : 8*S ≠ 0)] at hlog
  have hg := Real.log_le_sub_one_of_pos (show 0 < 8*S by positivity)
  have hp := mul_le_mul_of_nonneg_left
    (show Real.log (p.x^2/ε) ≤ (p.x^2/ε)/(8*S)+8*S by linarith) he.le
  have hc : ε*((p.x^2/ε)/(8*S)+8*S) = p.x^2/(8*S)+8*S*ε := by field_simp
  rw [hc] at hp
  have rat' := (div_le_iff₀ hs).mp rat
  have hp' := mul_le_mul_of_nonneg_right hp hs.le
  have hid : p.x^2/(8*S)*S=p.x^2/8 := by field_simp
  rw [add_mul,hid] at hp'
  unfold power
  nlinarith only [he.le, rat',hp',mul_nonneg (mul_nonneg he.le hs.le) (show 0 ≤ S-1 by linarith),
    mul_nonneg he.le (show 0 ≤ S-1 by linarith),sq_nonneg p.r,sq_nonneg p.x]

theorem start_energy {A : ℝ → ℝ} {ε E x : ℝ} (he : 0 < ε) (hE : 0 ≤ E)
    (hx : |x| = Real.sqrt ε * Real.exp (-E)) :
    x ≠ 0 ∧ power A ε ⟨x,0,0⟩ ≤ ε*(1+E) := by
  have hp : 0 < |x| := hx ▸ mul_pos (Real.sqrt_pos.2 he) (Real.exp_pos _)
  have hq : x^2/ε = Real.exp (2*(-E)) := by
    rw [← sq_abs, hx, mul_pow, Real.sq_sqrt he.le, two_mul, Real.exp_add, sq]
    field_simp
  have hX : x^2 ≤ ε := by
    apply (div_le_one he).mp
    rw [hq]
    exact Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨abs_pos.mp hp, ?_⟩
  simp only [power, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    zero_div,zero_add,mul_zero,zero_mul,sub_zero,add_zero,div_one,hq,Real.log_exp]
  linarith

end EoS.R3

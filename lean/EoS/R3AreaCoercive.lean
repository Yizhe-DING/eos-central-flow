module

public import EoS.R3AreaCoerciveStatement
public import EoS.R3Action

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open Filter MeasureTheory Set

private theorem rectangle_lower (e : ℝ) : Real.sqrt (2*(e-2)) ≤ Real.pi*J e := by
  let f (v : ℝ) := Real.sqrt (2*(e-W v))
  have hc : Continuous f := by unfold f W; fun_prop
  have cmp (v : ℝ) (hv : v ∈ Icc (-1:ℝ) 0) : Real.sqrt (2*(e-2)) ≤ f v := by
    have hex := Real.exp_le_one_iff.mpr (by linarith [hv.2] : 2*v ≤ 0)
    apply Real.sqrt_le_sqrt
    unfold W; linarith [hv.1]
  have sub := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (-1:ℝ) ≤ 0)
    (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _) cmp
  rw [intervalIntegral.integral_const] at sub
  norm_num only [zero_sub,neg_neg,one_smul] at sub
  have hR : 1 ≤ radius e := by unfold radius; linarith [abs_nonneg e]
  have big := intervalIntegral.integral_mono_interval (f:=f) (μ:=volume)
    (by linarith : -(radius e) ≤ -1) (by norm_num : (-1:ℝ) ≤ 0) (by linarith : 0 ≤ radius e)
    (.of_forall fun _ => Real.sqrt_nonneg _) (hc.intervalIntegrable _ _)
  rw [J,mul_div_cancel₀ _ Real.pi_ne_zero]
  exact sub.trans big

private theorem position_bound (v : ℝ) : |v| ≤ W v := by
  dsimp [W]
  by_cases hv : 0 ≤ v
  · rw [abs_of_nonneg hv,two_mul v,Real.exp_add]
    nlinarith only [pow_le_pow_left₀ (by linarith : 0 ≤ v+1) (Real.add_one_le_exp v) 2,
      sq_nonneg (v-1)]
  · rw [abs_of_neg (lt_of_not_ge hv)]
    linarith [Real.exp_pos (2*v)]

theorem area_coercive : AreaCoerciveStatement := by
  intro B hB C hC
  let N := 2+2*(Real.pi*C)^2
  let K := N+B+2*B*N+1
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hBN : 0 ≤ B := by linarith
  have hK : 1 ≤ K := by dsimp [K]; nlinarith only [hBN,hN,mul_nonneg hBN hN]
  refine ⟨K,hK,?_⟩
  intro b l u hb hBb harea
  let c := center b 1
  let e := (u^2/2 + V b 1 l)/b+c
  have bp : 0 < b := by linarith
  have shape := (scaling b 1 bp zero_lt_one).1 (l-c)
  change V b 1 (l-c+c) = b*(W (l-c)-c) at shape
  rw [sub_add_cancel] at shape
  have ee : e = u^2/(2*b)+W (l-c) := by dsimp [e]; rw [shape]; field_simp; ring
  have h := (scaling b 1 bp zero_lt_one).2.2 (u^2/2+V b 1 l)
  change envF b l u = Real.sqrt b*J e at h
  rw [h] at harea
  have small := rectangle_lower e
  have Jpos : 0 ≤ J e := nonneg_of_mul_nonneg_right ((Real.sqrt_nonneg _).trans small) Real.pi_pos
  have hs : 1/2 ≤ Real.sqrt b := (Real.le_sqrt (by norm_num) bp.le).mpr (by nlinarith)
  have ja : J e ≤ 2*C := by nlinarith only [harea,mul_le_mul_of_nonneg_right hs Jpos]
  have ed : e ≤ N := by
    by_cases h2 : 2 ≤ e
    · have a := Real.sq_sqrt (by linarith : 0 ≤ 2*(e-2))
      have upp := mul_le_mul_of_nonneg_left ja Real.pi_pos.le
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (small.trans upp) 2
      dsimp [N]; nlinarith only [a,hsq]
    · dsimp [N]; nlinarith only [lt_of_not_ge h2,sq_nonneg (Real.pi*C)]
  have ww := position_bound (l-c)
  have wp : 0 ≤ W (l-c) := (abs_nonneg _).trans ww
  have energyPos : 0 ≤ u^2/(2*b) := by positivity
  have hpos : |l-c| ≤ N := by linarith only [ee,ed,ww,energyPos]
  have cc : 0 ≤ c ∧ c ≤ B := by
    dsimp [c,center]; rw [div_one]
    constructor
    · have := Real.log_nonneg (show 1 ≤ 2*b by linarith); linarith
    · have := Real.log_le_sub_one_of_pos (show 0 < 2*b by positivity); linarith
  have up : u^2 ≤ N*(2*b) := (div_le_iff₀ (show 0<2*b by positivity)).mp
    (by linarith only [ee,ed,wp])
  have uK : u^2 ≤ K^2 := by
    dsimp [K] at *
    nlinarith only [up,mul_le_mul_of_nonneg_left hBb hN,hN,hBN,
      mul_nonneg (show 0 ≤ N+B+2*B*N+1 by linarith) (show 0 ≤ N+B+2*B*N by linarith)]
  refine ⟨?_,abs_le.mpr (abs_le_of_sq_le_sq' uK (by linarith))⟩
  have hh := abs_le.mp hpos
  apply abs_le.mpr
  dsimp [K]; constructor <;> nlinarith only [hh.1,hh.2,cc.1,cc.2,hBN,mul_nonneg hBN hN]

#print axioms area_coercive
end EoS.R3.Action

module

public import EoS.R3QuarticStatement
public import EoS.R3AreaCoerciveStatement
public import EoS.R3AverageAlgebra

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open Set

/-- A raw normalized step maps any compact input box into another fixed box. -/
theorem quartic_step_box {ψ : ℝ} (hψ : 0 ≤ ψ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ B : ℝ, K ≤ B ∧ ∀ t b l u : ℝ, 0 ≤ t → t ≤ 1 → |b| ≤ K → |l| ≤ K → |u| ≤ K →
      |quarticFastL ψ t l u| ≤ B ∧ |fastP 0 b t l u| ≤ B := by
  let box : Set (ℝ × ℝ × ℝ × ℝ) := Icc (-K,-K,-K,-K) (K,K,K,K)
  let f (p : ℝ × ℝ × ℝ × ℝ) :=
    |quarticFastL ψ p.1 p.2.2.1 p.2.2.2| + |fastP 0 p.2.1 p.1 p.2.2.1 p.2.2.2|
  have pos (v l t : ℝ) : 0 < 1+v+v^2+4*ψ*t^2*Real.exp (2*l) := by
    nlinarith only [sq_nonneg (v+1/2), mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hψ)
      (sq_nonneg t)) (Real.exp_pos (2*l)).le]
  have hc : Continuous f := by dsimp [f, quarticFastL,fastP]; fun_prop (disch := intro p; exact (pos _ _ _).ne')
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact box).bddAbove_image hc.continuousOn
  refine ⟨max K B,le_max_left _ _,?_⟩
  intro t b l u ht ht1 hb hl hu
  have hp : (t,b,l,u) ∈ box := ⟨⟨by linarith,(abs_le.mp hb).1,(abs_le.mp hl).1,(abs_le.mp hu).1⟩,
    ht1.trans hK,(abs_le.mp hb).2,(abs_le.mp hl).2,(abs_le.mp hu).2⟩
  have H := (hB ⟨_,hp,rfl⟩).trans (le_max_right K B)
  dsimp [f] at H
  constructor <;> linarith [abs_nonneg (quarticFastL ψ t l u),abs_nonneg (fastP 0 b t l u)]

theorem quartic_exp_lipschitz {a b C : ℝ} (ha : a ≤ C) (hb : b ≤ C) :
    |Real.exp a-Real.exp b| ≤ Real.exp C*|a-b| := by
  have one (x y : ℝ) : Real.exp x-Real.exp y ≤ Real.exp x*(x-y) := by
    have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
    rw [←Real.exp_add, show x+(y-x)=y by ring] at H
    linarith only [H]
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact (one a b).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (sub_nonneg.mpr h))
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)),abs_of_nonpos (sub_nonpos.mpr h)]
    simpa only [neg_sub] using (one b a).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (sub_nonneg.mpr h))

end EoS.R3.Action

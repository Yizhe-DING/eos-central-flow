module
public import EoS.R5FermiCoreStatement
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Transport a coordinate normal window to ambient test directions at a
moving footpoint. The extra error is proportional to the frame variation
and to the squared scaled normal amplitude. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec)
open Finset
variable {n d : ℕ}

private theorem bilinear_difference {u w a b : Vec d} (hu : ‖u‖≤1) (hw : ‖w‖≤1) :
    |inner ℝ u a * inner ℝ w a - inner ℝ u b * inner ℝ w b| ≤
      (‖a‖+‖b‖)*‖a-b‖ := by
  have one (v z : Vec d) (hv : ‖v‖ ≤ 1) : |inner ℝ v z| ≤ ‖z‖ :=
    (abs_real_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg _) hv)
  rw [show inner ℝ u a * inner ℝ w a - inner ℝ u b * inner ℝ w b =
    inner ℝ u a * inner ℝ w (a-b) + inner ℝ u (a-b) * inner ℝ w b by
      rw [inner_sub_right,inner_sub_right]; ring]
  exact (abs_add_le ..).trans (by
    simp only [abs_mul]
    calc _ ≤ ‖a‖*‖a-b‖ + ‖a-b‖*‖b‖ := add_le_add
              (mul_le_mul (one _ _ hu) (one _ _ hw) (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul (one _ _ hu) (one _ _ hw) (abs_nonneg _) (norm_nonneg _))
         _ = _ := by ring)

theorem moving_window {L : ℕ} (hL : 0<L) (N : Vec n →ₗᵢ[ℝ] Vec d)
    (F : ℕ → Vec n →ₗᵢ[ℝ] Vec d) (ξ : ℕ → Vec n) {δ A η σ R : ℝ} (hd : 0<δ)
    (hη : 0≤η) (v : Vec n) (normal : ∀ j<L, ‖ξ j‖≤A*δ)
    (variation : ∀ j<L, ‖(F j).toContinuousLinearMap-N.toContinuousLinearMap‖ ≤ η)
    (coord : ∀ a b : Vec n, ‖a‖≤1 → ‖b‖≤1 →
      |(∑ j ∈ range L, inner ℝ a (ξ j) * inner ℝ b (ξ j))/(L*δ^2) -
        σ * inner ℝ a v * inner ℝ b v| ≤ R)
    (u w : Vec d) (hu : ‖u‖≤1) (hw : ‖w‖≤1) :
    |(∑ j ∈ range L, inner ℝ u (F j (ξ j)) * inner ℝ w (F j (ξ j)))/(L*δ^2) -
      σ * inner ℝ u (N v) * inner ℝ w (N v)| ≤ R + 2*A^2*η := by
  let J := N.toContinuousLinearMap
  have jn : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one (by intro x; simp [J])
  have adj (x : Vec d) (hx : ‖x‖≤1) : ‖J.adjoint x‖≤1 := by
    refine (J.adjoint.le_opNorm _).trans ?_
    have op : ‖J.adjoint‖ = ‖J‖ := ContinuousLinearMap.adjoint.norm_map J
    rw [op]
    exact (mul_le_mul jn hx (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  let a (j : ℕ) := inner ℝ u (F j (ξ j)) * inner ℝ w (F j (ξ j))
  let b (j : ℕ) := inner ℝ u (N (ξ j)) * inner ℝ w (N (ξ j))
  have point (j : ℕ) (hj : j<L) : |a j-b j| ≤ 2*(A*δ)^2*η := by
    have ch : ‖F j (ξ j)-N (ξ j)‖ ≤ η*‖ξ j‖ :=
      (((F j).toContinuousLinearMap-J).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (variation j hj) (norm_nonneg _))
    exact (bilinear_difference hu hw).trans (by
      simp only [LinearIsometry.norm_map]
      calc _ ≤ (‖ξ j‖+‖ξ j‖)*(η*‖ξ j‖) :=
              mul_le_mul_of_nonneg_left ch (by positivity)
           _ = 2*‖ξ j‖^2*η := by ring
           _ ≤ _ := by gcongr; exact normal j hj)
  have bound := coord (J.adjoint u) (J.adjoint w) (adj u hu) (adj w hw)
  simp_rw [ContinuousLinearMap.adjoint_inner_left] at bound
  let den : ℝ := L*δ^2
  have hp : 0<den := by dsimp [den]; positivity
  have sum : |(∑ j ∈ range L, a j)/den - (∑ j ∈ range L, b j)/den| ≤ 2*A^2*η := by
    rw [← sub_div,abs_div,abs_of_pos hp,← sum_sub_distrib]
    apply (div_le_iff₀ hp).mpr
    calc _ ≤ ∑ j ∈ range L, |a j-b j| := abs_sum_le_sum_abs _ _
         _ ≤ ∑ _j ∈ range L, 2*(A*δ)^2*η := sum_le_sum (fun j hj => point j (mem_range.mp hj))
         _ = _ := by simp [den]; ring
  exact (abs_sub_le _ ((∑ j ∈ range L, b j)/den) _).trans
    ((add_le_add sum bound).trans_eq (add_comm ..))

#print axioms moving_window
end EoS.R5.FermiCore

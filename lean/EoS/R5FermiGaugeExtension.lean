module
public import EoS.R5FermiForceDivision
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! R5-04. Target: extend the local fiber coefficient smoothly so that the
adapted pullbacks satisfy the global regularity in Flat.Data. Progress:
cut off the operator, keeping a neighborhood of the base point unchanged.
Next: use the operator only inside the orthogonal coordinate neighborhood. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec)
open Filter Metric Set
open scoped ContDiff Topology
variable {m q : ℕ}

/-- Only the coordinate operator used to define globally smooth pullbacks
is extended. Its orthogonal representative is preserved on the smaller ball. -/
theorem local_operator_extension {U : Set (Vec m)} (op : IsOpen U) {y₀ : Vec m} (mem : y₀∈U)
    {A : Vec m → Vec (q+1) →L[ℝ] Vec (q+1)} (reg : ContDiffOn ℝ ∞ A U) :
    ∃ (V : Set (Vec m)) (B : Vec m → Vec (q+1) →L[ℝ] Vec (q+1)), IsOpen V ∧ y₀∈V ∧ V⊆U ∧
      ContDiff ℝ ∞ B ∧ EqOn B A V := by
  obtain ⟨r,hr,inU⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds mem)
  let χ : ContDiffBump y₀ := ⟨r/4,r/2,by positivity,by linarith⟩
  let V := ball y₀ χ.rIn
  let B (y : Vec m) := χ y • A y
  have ts : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (show χ.rOut < r by change r/2<r; linarith)).trans inU
  refine ⟨V,B,isOpen_ball,mem_ball_self χ.rIn_pos,
    (ball_subset_closedBall.trans (closedBall_subset_closedBall χ.rIn_lt_rOut.le)).trans
      (χ.tsupport_eq ▸ ts),contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases h : y∈tsupport χ
    · exact χ.contDiff.contDiffAt.smul ((reg y (ts h)).contDiffAt (op.mem_nhds (ts h)))
    · apply (contDiffAt_const (c:=(0 : Vec (q+1) →L[ℝ] Vec (q+1)))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h] with z hz
      change χ z • A z = 0
      have zero : χ z = (0:ℝ) := image_eq_zero_of_notMem_tsupport hz
      rw [zero]
      exact zero_smul ℝ (A z)
  · intro y hy
    simp [B,χ.one_of_mem_closedBall (ball_subset_closedBall hy)]

#print axioms local_operator_extension
end EoS.R5.FermiCore

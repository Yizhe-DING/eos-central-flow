module
public import EoS.R5FermiCoreStatement
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! A local smooth inverse with an exact product source. Shrinking both
radii keeps the derivative invertible above every point of the target. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Set Filter Metric
open scoped ContDiff Topology

theorem local_tube_lt {m q d : ℕ} (f : Pt m q → Vec d) (hf : ContDiff ℝ ∞ f)
    (L : Pt m q ≃L[ℝ] Vec d) (hL : HasFDerivAt f (L : _ →L[ℝ] _) 0)
    (V : Set (Vec m)) (hV : V ∈ 𝓝 0) (R : ℝ) (hR : 0 < R) :
    ∃ U : Set (Vec m), IsOpen U ∧ 0 ∈ U ∧ U ⊆ V ∧
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ e : OpenPartialHomeomorph (Pt m q) (Vec d),
      e.source = U ×ˢ ball 0 r ∧ (e : _ → _) = f ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hL (by simp)
  have he : (0 : Pt m q) ∈ e.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hL _
  have inv : ∀ᶠ x in 𝓝 (0 : Pt m q), fderiv ℝ f x ∈
      range ((↑) : (Pt m q ≃L[ℝ] Vec d) → Pt m q →L[ℝ] Vec d) := by
    apply (hf.continuous_fderiv (by simp)).continuousAt.preimage_mem_nhds
    rw [hL.fderiv]
    exact L.nhds
  obtain ⟨a, ha, sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds he) inv)
  obtain ⟨b, hb, subV⟩ := Metric.mem_nhds_iff.mp hV
  let r := min (min a b) R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hmin : r < min (min a b) R := by
    have hp : 0 < min (min a b) R := by positivity
    dsimp [r]; linarith
  have hra : r ≤ a := hmin.le.trans ((min_le_left ..).trans (min_le_left ..))
  have hrb : r ≤ b := hmin.le.trans ((min_le_left ..).trans (min_le_right ..))
  let U := ball (0 : Vec m) r
  let P := U ×ˢ ball (0 : Vec (q+1)) r
  have hP : IsOpen P := isOpen_ball.prod isOpen_ball
  have inside : ∀ x ∈ P, x ∈ e.source ∩ {y | fderiv ℝ f y ∈
      range ((↑) : (Pt m q ≃L[ℝ] Vec d) → Pt m q →L[ℝ] Vec d)} := by
    intro x hx
    apply sub
    apply ball_subset_ball hra
    rw [show (0 : Pt m q) = ((0 : Vec m), (0 : Vec (q+1))) from rfl, ← ball_prod_same]
    exact hx
  let tube := e.restrOpen P hP
  have source : tube.source = P := inter_eq_right.mpr (fun x hx => (inside x hx).1)
  refine ⟨U, isOpen_ball, mem_ball_self hr, (ball_subset_ball hrb).trans subV,
    r, hr, hmin.trans_le (min_le_right ..), tube, source, rfl, ?_⟩
  intro z hz
  obtain ⟨A, hA⟩ := (inside (tube.symm z) (source ▸ tube.map_target hz)).2
  have deriv : HasFDerivAt f (A : _ →L[ℝ] _) (tube.symm z) := by
    rw [hA]
    exact (hf.differentiable (by simp) _).hasFDerivAt
  exact (tube.contDiffAt_symm hz deriv hf.contDiffAt).contDiffWithinAt

theorem local_tube {m q d : ℕ} (f : Pt m q → Vec d) (hf : ContDiff ℝ ∞ f)
    (L : Pt m q ≃L[ℝ] Vec d) (hL : HasFDerivAt f (L : _ →L[ℝ] _) 0)
    (V : Set (Vec m)) (hV : V ∈ 𝓝 0) :
    ∃ U : Set (Vec m), IsOpen U ∧ 0 ∈ U ∧ U ⊆ V ∧
    ∃ r : ℝ, 0 < r ∧ ∃ e : OpenPartialHomeomorph (Pt m q) (Vec d),
      e.source = U ×ˢ ball 0 r ∧ (e : _ → _) = f ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨U, hU, h0, sub, r, hr, _, e, he⟩ := local_tube_lt f hf L hL V hV 1 one_pos
  exact ⟨U, hU, h0, sub, r, hr, e, he⟩

end EoS.R5.FermiCore

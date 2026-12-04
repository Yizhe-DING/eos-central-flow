module

public import EoS.Prelude
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section
noncomputable section
namespace EoS.TwoMode

open Set
open scoped Topology

/-- Solutions on arbitrarily long centered intervals glue along their common
initial condition. On each compact time segment local Lipschitz continuity
gives one Lipschitz bound on the union of the two solution images. -/
theorem glue_intervals {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → V) (hf : ContDiff ℝ 1 f) (p : V)
    (finite : ∀ T : ℝ, 0 < T → ∃ γ : ℝ → V, γ 0 = p ∧
      ∀ t ∈ Ioo (-T) T, HasDerivAt γ (f (γ t)) t) :
    ∃ γ : ℝ → V, γ 0 = p ∧ ∀ t, HasDerivAt γ (f (γ t)) t := by
  classical
  have found (r : ℝ) := finite (|r|+1) (by positivity)
  choose g g0 dg using found
  have compat (i j t : ℝ) (hi : |t| < |i|+1) (hj : |t| < |j|+1) :
      g i t = g j t := by
    let r := (|t| + min (|i|+1) (|j|+1))/2
    have hm := lt_min hi hj
    have ht : |t| < r := by dsimp [r]; linarith
    have hp : 0 < r := (abs_nonneg t).trans_lt ht
    have hr : r < min (|i|+1) (|j|+1) := by dsimp [r]; linarith
    have subI (s : ℝ) (hs : r < |s|+1) : Icc (-r) r ⊆ Ioo (-(|s|+1)) (|s|+1) :=
      fun x hx => ⟨by linarith [hx.1], hx.2.trans_lt hs⟩
    have gi (z : ℝ) (hz : z ∈ Icc (-r) r) := dg i z (subI i (hr.trans_le (min_le_left ..)) hz)
    have gj (z : ℝ) (hz : z ∈ Icc (-r) r) := dg j z (subI j (hr.trans_le (min_le_right ..)) hz)
    let S := (g i '' Icc (-r) r) ∪ (g j '' Icc (-r) r)
    have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn (HasDerivAt.continuousOn gi)).union
      (isCompact_Icc.image_of_continuousOn (HasDerivAt.continuousOn gj))
    obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
      hf.locallyLipschitz.locallyLipschitzOn
    apply ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => S)
      (fun _ _ => hK) (show (0:ℝ) ∈ Ioo (-r) r from ⟨by linarith,hp⟩)
      (fun z hz => ⟨gi z (Ioo_subset_Icc_self hz), Or.inl ⟨z,Ioo_subset_Icc_self hz,rfl⟩⟩)
      (fun z hz => ⟨gj z (Ioo_subset_Icc_self hz), Or.inr ⟨z,Ioo_subset_Icc_self hz,rfl⟩⟩)
      ((g0 i).trans (g0 j).symm)
    exact abs_lt.mp ht
  refine ⟨fun t => g t t, g0 0, ?_⟩
  intro t
  have ht := abs_lt.mp (show |t| < |t|+1 by linarith)
  apply (dg t t ht).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact compat s t s (by linarith) (abs_lt.mpr hs)

end EoS.TwoMode

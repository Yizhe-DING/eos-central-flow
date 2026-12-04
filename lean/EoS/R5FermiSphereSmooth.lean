module
public import EoS.R5FermiSphereLoss

/-! The radial cutoff extends both ambient losses smoothly across the origin. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.SphereWitness
open Flat (Vec)
open Filter Metric
open scoped ContDiff Topology

theorem global_smooth_losses : ContDiff ℝ ∞ lossG ∧ ContDiff ℝ ∞ lossH := by
  have atZero : ∀ᶠ z : Vec 3 in 𝓝 0, lossG z = 0 ∧ lossH z = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Vec 3) (by norm_num : (0 : ℝ) < 1 / 2)]
      with z hz
    have hz' : ‖z‖ ≤ 1/2 := (by simpa only [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < 1/2).le
    simp [lossG, lossH, cutoff_zero hz']
  constructor <;> apply contDiff_iff_contDiffAt.mpr <;> intro z
  · by_cases hz : z = 0
    · subst z
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (atZero.mono fun _ h => h.1)
    · exact (smooth_losses hz).1
  · by_cases hz : z = 0
    · subst z
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (atZero.mono fun _ h => h.2)
    · exact (smooth_losses hz).2

#print axioms global_smooth_losses
end EoS.R5.FermiCore.SphereWitness

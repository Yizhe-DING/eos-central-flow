module
public import EoS.R5FermiCoreStatement

/-! Every point of the zero section has physical entries at each fixed
depth. The chosen displacement lies entirely in the critical normal line. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
variable {m q d : ℕ}

theorem exists_entry (D : Data m q d) {y : Vec m} (hy : y ∈ D.flat.openSet) (E : ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ μ →
      ∃ p ∈ D.chart.source, Flat.Entry D.flat 0 ε E y p := by
  let v := D.flat.v y
  let drive := inner ℝ v (Flat.grad (fun x => D.flat.h (y,x)) 0)
  let a := fun ε : ℝ => Real.sqrt ε * Real.exp (-E) - ε * drive / D.flat.s y
  let seed := fun ε : ℝ => a ε • v
  have hc : ContinuousAt seed 0 := by
    dsimp [seed, a]; fun_prop
  have hz : seed 0 = 0 := by simp [seed, a]
  obtain ⟨r, hr, near⟩ := Metric.continuousAt_iff.mp hc D.radius D.radius_pos
  refine ⟨r/2, by positivity, ?_⟩
  intro ε he he'
  have hn := near (x := ε) (by rw [Real.dist_eq, sub_zero, abs_of_pos he]; linarith)
  have hv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, D.flat.unit y hy]; norm_num
  have hproj : inner ℝ v (seed ε) = a ε := by simp only [seed, real_inner_smul_right, hv, mul_one]
  refine ⟨(y, seed ε), D.source_eq ▸ ⟨hy, hz ▸ hn⟩, hy, by simp, ?_, ?_⟩
  · change ‖seed ε - inner ℝ v (seed ε) • v‖ ≤ 0 * ε
    simp [hproj, seed]
  · change |inner ℝ v (seed ε) + ε * drive / D.flat.s y| = _
    rw [hproj, show a ε + ε * drive / D.flat.s y = Real.sqrt ε * Real.exp (-E) by unfold a; ring,
      abs_of_nonneg (by positivity)]

#print axioms exists_entry
end EoS.R5.FermiCore

module

public import EoS.NoiseR3GaussianStatement
public import EoS.NoiseR3
import Mathlib.Probability.StrongLaw

@[expose] public section
noncomputable section
namespace EoS.NoiseR3

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Function

instance : IsProbabilityMeasure gaussianNoise := by unfold gaussianNoise; infer_instance

/-- Each squared coordinate has the law of the square of a standard normal. -/
private theorem square_law (i : ℕ) :
    IdentDistrib (fun ξ : ℕ → ℝ => (ξ i)^2) (fun u : ℝ => u^2) gaussianNoise (gaussianReal 0 1) := by
  have h : IdentDistrib (fun ξ : ℕ → ℝ => ξ i) id gaussianNoise (gaussianReal 0 1) := by
    refine ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, ?_⟩
    simp [gaussianNoise, Measure.infinitePi_map_eval]
  exact h.comp (u:=fun u : ℝ => u^2) (by fun_prop)

theorem gaussian_separation : GaussianStatement := by
  let X (i : ℕ) (ξ : ℕ → ℝ) := (ξ i)^2
  have hint : Integrable (X 0) gaussianNoise := (square_law 0).integrable_iff.mpr
    ((memLp_id_gaussianReal (μ:=0) (v:=1) 2).integrable_sq)
  have hindep : iIndepFun X gaussianNoise :=
    iIndepFun_infinitePi (X:=fun (_ : ℕ) (u : ℝ) => u^2) (by fun_prop)
  have hmean : ∫ ξ, X 0 ξ ∂gaussianNoise = 1 := by
    rw [(square_law 0).integral_eq]
    have h := variance_fun_id_gaussianReal (μ:=0) (v:=1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa using h
  have law := strong_law_ae_real X hint (fun _ _ h => hindep.indepFun h)
    (fun i => (square_law i).trans (square_law 0).symm)
  rw [hmean] at law
  filter_upwards [law] with ξ h
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (h.eventually (Ioo_mem_nhds (by norm_num : (9:ℝ)/10 < 1) (by norm_num : (1:ℝ)<11/10)))
  filter_upwards [eventually_ge_atTop (max 1 M)] with N hN
  have hn : 0 < N := by omega
  have dn : (0:ℝ) < N := by exact_mod_cast hn
  have d2 : (0:ℝ) < (↑(N+N):ℝ) := by positivity
  have a := (div_lt_iff₀ dn).mp (hM N (by omega)).2
  have b := (lt_div_iff₀ d2).mp (hM (N+N) (by omega)).1
  dsimp only [X] at a b
  rw [Finset.sum_range_add,Nat.cast_add] at b
  apply block_separation N hn ξ
  linarith

#print axioms gaussian_separation
end EoS.NoiseR3

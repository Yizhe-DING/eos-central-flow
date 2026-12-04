module

public import EoS.NoiseR3GaussianStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Noise

open MeasureTheory ProbabilityTheory Filter EoS.Delay EoS.NoiseR3

open scoped ENNReal

def WeakNoiseDelay : Prop :=
  ∃ ν : ℕ → ℝ,
    (∀ n, 0 < ν n ∧ ν n ≤ εN (n+1) * Real.exp (-(1 / εN (n+1))^2)) ∧
    Tendsto (fun n => ν n / Real.sqrt (εN (n+1))) atTop (nhds 0) ∧
    ∀ n : ℕ, let N := n+1; let k := 17*N;
      (1 : ℝ≥0∞) - 1 / (n+2 : ℝ≥0∞) ≤
        gaussianNoise {ξ | 1/256 ≤ (path (εN N) (ν n) ξ k).y -
            projectedY ((k : ℝ) * εN N)}

end EoS.R4.Noise

module

public import EoS.NoiseR3Statement
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
noncomputable section
namespace EoS.NoiseR3

open MeasureTheory ProbabilityTheory Filter
open EoS.Delay

/-- Canonical joint law of independent standard Gaussian transverse innovations. -/
def gaussianNoise : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

/-- For almost every Gaussian innovation sequence, all sufficiently fine
    grids have macroscopic tracking error after the projected flow is active. -/
def GaussianStatement : Prop :=
  ∀ᵐ ξ ∂gaussianNoise, ∀ᶠ N : ℕ in atTop,
    let ε : ℝ := 1 / (2 * N)
    ∃ k : ℕ, N ≤ k ∧ k ≤ 2*N+1 ∧
      1/8 ≤ |(path ε (16*Real.sqrt ε) ξ k).y - projectedY ((k:ℝ)*ε)|

end EoS.NoiseR3

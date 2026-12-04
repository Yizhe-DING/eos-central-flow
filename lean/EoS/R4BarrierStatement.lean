module

public import EoS.NoiseR3GaussianStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Barrier

open MeasureTheory ProbabilityTheory Filter

def stationary (s c : ℝ) := c^2/(s*(2-s))

def moments (s c m : ℝ) : ℕ → ℝ
  | 0 => m
  | k+1 => (1-s)^2 * moments s c m k + c^2

def barrier (c s : ℝ) := (c^2/4)*(Real.log s - Real.log (2-s))

def FrozenMomentLaw : Prop := ∀ s c : ℝ, 0 < s → s < 2 →
  (∀ a : ℝ, (∫ ξ : ℝ, ((1-s)*a+c*ξ)^2 ∂gaussianReal 0 1) = (1-s)^2*a^2+c^2) ∧
  (∀ m : ℝ, ((1-s)^2*m+c^2 = m ↔ m = stationary s c)) ∧
  (∀ (m : ℝ) (k : ℕ), moments s c m k - stationary s c =
    ((1-s)^2)^k*(m-stationary s c)) ∧
  (∀ m : ℝ, Tendsto (moments s c m) atTop (nhds (stationary s c))) ∧
  HasDerivAt (barrier c) (stationary s c/2) s

end EoS.R4.Barrier

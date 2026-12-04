module

public import EoS.R4Statement
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
noncomputable section
namespace EoS.R4.Gaussian
open MeasureTheory ProbabilityTheory

def square (x : Plane) := x.1^2+x.2^2

/-- Symmetric stopped transition, including arbitrarily large unit-variance
Gaussian innovations, with the original diffusion scale after rescaling. -/
def SquareStatement : Prop := ∀ L r a : ℝ, 1≤L → 0<r → r≤1 → 0<a →
  ∃ C : ℝ, 1≤C ∧ ∀ δ τ : ℝ, ∀ e d : Plane, ∀ S inc : ℝ → ℝ,
    0<δ → δ≤1 → ‖e‖≤r →
    ‖d-e‖≤L*δ^2*‖e‖+2*L*δ^3 →
    (∀ g, 0≤S g ∧ S g≤1) →
    (∀ g, |τ*g|≤a → |inc g|≤L*|τ*g| ∧ |inc g+inc (-g)|≤L*(τ*g)^2 ∧
        S g≤(d.1^2+(d.2+inc g)^2)/r^2) →
    (∫⁻ g : ℝ, (ENNReal.ofReal (S g)+ENNReal.ofReal (S (-g)))/2 ∂gaussianReal 0 1) ≤
      ENNReal.ofReal ((1+C*δ^2)*square e/r^2 + C*(δ^3+τ^2))

end EoS.R4.Gaussian

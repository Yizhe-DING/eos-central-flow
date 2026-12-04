module

public import EoS.R3AveragingStatement
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open scoped ContDiff

abbrev CircleState := ℝ × (ℝ × ℝ)
def positiveCylinder : Set CircleState := {p | 0 < p.1}
def rotate (θ : ℝ) (p : CircleState) : CircleState :=
  (p.1, p.2.1*Real.cos θ+p.2.2*Real.sin θ, -p.2.1*Real.sin θ+p.2.2*Real.cos θ)

def circleMean (f : CircleState → ℝ) (p : CircleState) :=
  (∫ θ in (0:ℝ)..2*Real.pi, f (rotate θ p))/(2*Real.pi)

def circlePrimitive (f : CircleState → ℝ) (p : CircleState) :=
  (∫ θ in (0:ℝ)..2*Real.pi, θ*f (rotate θ p))/(2*Real.pi)

/-- Smooth inversion of the rotation generator on mean-zero data, with a
    positive external parameter. The center (x,u)=(0,0) belongs to the domain. -/
def CircleStatement : Prop := ∀ f : CircleState → ℝ,
  ContDiffOn ℝ ∞ f positiveCylinder →
  ContDiffOn ℝ ∞ (circlePrimitive f) positiveCylinder ∧
  ∀ p ∈ positiveCylinder, HasDerivAt (fun θ => circlePrimitive f (rotate θ p))
    (f p - circleMean f p) 0

end EoS.R3.Action

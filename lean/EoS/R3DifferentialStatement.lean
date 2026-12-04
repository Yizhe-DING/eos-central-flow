module

public import EoS.R3CircleStatement

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open scoped ContDiff

def phaseArea (p : CircleState) := envF p.1 p.2.1 p.2.2
def phaseField (p : CircleState) : CircleState := (0,p.2.2,drive p.1 p.2.1)

/-- The differential question for the actual area on the positive cylinder.
All derivatives and identities include the elliptic centre. -/
def DifferentialCorrector : Prop :=
  ∃ h P C : CircleState → ℝ,
  ContDiffOn ℝ ∞ phaseArea positiveCylinder ∧
  ContDiffOn ℝ ∞ h positiveCylinder ∧ ContDiffOn ℝ ∞ P positiveCylinder ∧
  ContDiffOn ℝ ∞ C positiveCylinder ∧
  ∀ p ∈ positiveCylinder,
    (∀ e : CircleState, fderiv ℝ phaseArea p e =
      P p*e.1 + h p*(-drive p.1 p.2.1*e.2.1+p.2.2*e.2.2)) ∧
    fderiv ℝ h p (phaseField p) = 0 ∧ fderiv ℝ C p (phaseField p) = -P p

def TaylorCorrectorStatement : Prop := DifferentialCorrector → UniversalCorrector

end EoS.R3.Action

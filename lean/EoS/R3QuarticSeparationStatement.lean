module

public import EoS.R3QuarticStatement
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section
namespace EoS.R3.Action

/-- At every slow state the normal derivatives through order three agree.
At slow time one the two actual orbits stay a positive action distance
apart along every sufficiently fine reciprocal-integer grid. -/
def QuarticSeparationStatement : Prop :=
  (∀ ε r z : ℝ, ∀ j : ℕ, j < 4 →
    iteratedDeriv j (fun x => quarticLoss (1/64) ε x r z) 0 =
      iteratedDeriv j (fun x => quarticLoss 0 ε x r z) 0) ∧
  ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let ε := 1/((n:ℝ)+1)
    let x := Real.sqrt ε
    quarticArea ε (quarticOrbit 0 ε x (n+1))+η ≤
      quarticArea ε (quarticOrbit (1/64) ε x (n+1))

end EoS.R3.Action

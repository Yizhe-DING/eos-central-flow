module

public import EoS.R3ActionStatement

@[expose] public section
noncomputable section
namespace EoS.R3.Action

/-- Fixed-action A3 cannot extend with uniform absolute accuracy to all
ε(1+E)→0. The comparison already fails at the first positive slow grid time
in the actual changing-multiplier sliding model. -/
def ColdStepStatement : Prop := ∀ ε E : ℝ, 0 < ε → ε ≤ 1 → 1 ≤ E →
  let A : ℝ → ℝ := fun _ => 1
  let x := Real.sqrt ε * Real.exp (-E)
  stateArea A ε (orbit A ε x 1) - stateArea A ε (orbit A ε x 0) ≥
    ε*E*Real.sqrt E/(12*Real.pi)

/-- A concrete admissible sequence whose one-step absolute action defect
is bounded away from zero. -/
def ColdSequenceStatement : Prop :=
  let ε := fun n : ℕ => 1/((n:ℝ)+1)^3
  let E := fun n : ℕ => ((n:ℝ)+1)^2
  let A : ℝ → ℝ := fun _ => 1
  Filter.Tendsto (fun n => ε n*(1+E n)) Filter.atTop (nhds 0) ∧
  ∀ n, let x := Real.sqrt (ε n)*Real.exp (-E n)
       stateArea A (ε n) (orbit A (ε n) x 1) - stateArea A (ε n) (orbit A (ε n) x 0) ≥
         1/(12*Real.pi)

end EoS.R3.Action

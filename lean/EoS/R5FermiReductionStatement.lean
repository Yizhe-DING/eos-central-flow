module
public import EoS.R5RobustStatement
public import EoS.R5FermiGaugeMap

/- Test the prescribed moving Fermi eigenframe with the original admissibility
predicate. Even agreeing with the true tangent step at the two legal entrances
is impossible for an admissible extension. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiGauge.Model

def ReductionObstructionStatement : Prop :=
  (∀ T : ℝ, Flat.Flow data T center) ∧
  (∀ t : ℝ, 0 < t → ∀ w : ℝ, w=t^2 ∨ w= -t^2 →
    Flat.Entry data 1 (t^2) 0 (center 0) (seed t w)) ∧
  (∀ t w : ℝ, (remainder (t^2) (seed t w)).1 1 = -t*w) ∧
  ¬ ∃ ρ : ℝ → Flat.Pt 2 1 → Flat.Pt 2 1, Robust.Admissible data ρ ∧
    ∀ t : ℝ, 0 < t → ∀ w : ℝ, w=t^2 ∨ w= -t^2 →
      (ρ (t^2) (seed t w)).1 1 = (remainder (t^2) (seed t w)).1 1

end EoS.R5.FermiGauge.Model

module
public import EoS.R5FermiReductionStatement
public import EoS.R5FermiGaugeObstruction
public import EoS.R5FermiGaugeTrace

/- Apply the full-tube predicate to the exact Euclidean update in the
prescribed smooth eigenframe. The contradiction uses only genuine entries. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiGauge.Model

theorem reduction_obstruction : ReductionObstructionStatement := by
  refine ⟨center_flow,?_,remainder_y,?_⟩
  · intro t ht w hw
    apply entry ht
    rcases hw with rfl | rfl <;> simp [abs_of_nonneg (sq_nonneg t)]
  · rintro ⟨ρ,admissible,matchY⟩
    apply GaugeTest.no_entrance_factor
    apply GaugeTest.entranceFactor_of_admissible data ρ GaugeTest.discrepancy (Set.mem_univ _) rfl admissible
    intro t ht w hw
    exact (matchY t ht w hw).trans (remainder_y_discrepancy t w)

/-- The perturbation is forced by the complete inverse-chart Euclidean step. -/
theorem actual_not_admissible : ¬ Robust.Admissible data remainder := by
  intro valid
  exact reduction_obstruction.2.2.2 ⟨remainder, valid, fun _ _ _ _ => rfl⟩

example : type_of% reduction_obstruction = ReductionObstructionStatement := rfl
#print axioms reduction_obstruction
#print axioms actual_not_admissible

end EoS.R5.FermiGauge.Model

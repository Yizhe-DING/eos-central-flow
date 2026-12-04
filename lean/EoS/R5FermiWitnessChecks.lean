module
public import EoS.R5FermiCore
public import EoS.R5FermiFlatWitness
public import EoS.R5FermiParabolicWitness
public import EoS.R5FermiSphereWitness
public import EoS.R5FermiWitnessEntry

/-! The three statements frozen before construction, followed by physical
applications with admissible initial data on the very same positive-time arc. -/
@[expose] public section
noncomputable section
namespace EoS.Checks.R5.FermiWitness
open EoS.R5 FermiCore
open Flat (Vec)

example : FlatEmbeddingWitness.Statement := FlatEmbeddingWitness.flat_witness
example : ParabolicTilt.FermiWitnessStatement := ParabolicTilt.parabolic_fermi_witness
example : SphereWitness.Statement := SphereWitness.sphere_witness

def Realized {m q d : ℕ} (D : Data m q d) (T : ℝ) (Y : ℝ → Vec m) : Prop :=
  0 < T ∧ Cone.Flow (asCone D) T Y ∧ CoreOn D ∧
  ∀ E : ℝ, 0 ≤ E → ∃ μ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ μ →
    ∃ p ∈ D.chart.source, Flat.Entry D.flat 0 ε E (Y 0) p

private theorem realize {m q d : ℕ} {D : Data m q d} {T Y} (hT : 0 < T)
    (flow : Cone.Flow (asCone D) T Y) (core : CoreOn D) : Realized D T Y :=
  ⟨hT, flow, core, fun E _ => exists_entry D (flow 0 ⟨le_rfl, hT.le⟩).1 E⟩

theorem flat_application (a : ℝ) (ha : a = 1/64 ∨ a = 1/8) :
    ∃ (D : Data 2 2 5) (T : ℝ) (Y : ℝ → Vec 2), Realized D T Y ∧ D.flat = Flat.Witness.flatData a ∧
      Cone.kappa (asCone D) (Y 0) = 16*a-52/75 := by
  obtain ⟨D, same, _, _, iso, rate, T, Y, hT, start, flow, _⟩ :=
    FlatEmbeddingWitness.flat_witness a ha
  exact ⟨D,T,Y,realize hT flow (isometric_core 2 2 5 (by decide) D iso),
    same, start ▸ rate⟩

theorem parabolic_application : ∃ (D : Data 2 0 3) (T : ℝ) (Y : ℝ → Vec 2), Realized D T Y ∧ IsometricCoordinates D ∧
    Cone.kappa (asCone D) (Y 0) = -1 := by
  obtain ⟨D,T,Y,hT,start,flow,iso,_,_,_,_,_,rate⟩ := ParabolicTilt.parabolic_fermi_witness
  exact ⟨D,T,Y,realize hT flow (isometric_core 2 0 3 (by decide) D iso),
    iso, start ▸ rate⟩

theorem sphere_application : ∃ (D : Data 2 0 3) (T : ℝ) (Y : ℝ → Vec 2), Realized D T Y ∧ ∃ v,
    Robust.metricHessDiag D.metric D.flat.s (Y 0) v ≠ Flat.hess D.flat.s (Y 0) v v := by
  obtain ⟨D,_,_,_,_,_,_,T,Y,hT,_,_,hess,_,flow⟩ := SphereWitness.sphere_witness
  exact ⟨D,T,Y,realize hT flow (general_core 2 0 3 (by decide) D),hess⟩

#print axioms FlatEmbeddingWitness.flat_witness
#print axioms ParabolicTilt.parabolic_fermi_witness
#print axioms SphereWitness.sphere_witness
#print axioms flat_application
#print axioms parabolic_application
#print axioms sphere_application
end EoS.Checks.R5.FermiWitness

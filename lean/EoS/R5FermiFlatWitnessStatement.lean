module
public import EoS.R5FermiCoreStatement
public import EoS.R5FlatWitnessData

/-! The two audited A4 losses in their standard Cartesian embedding in five
dimensions. The same positive-time flow admits physical inputs at every fixed
bounded seed depth for all sufficiently small step sizes. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.FlatEmbeddingWitness
open Flat (Vec)

def Statement : Prop := ∀ p : ℝ, p = 1/64 ∨ p = 1/8 →
  ∃ D : Data 2 2 5, D.flat = Flat.Witness.flatData p ∧
    (∀ y, D.gamma y = (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 3)).symm (y,0)) ∧
    (∀ y v, D.frame y v = (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 3)).symm (0,v)) ∧
    IsometricCoordinates D ∧ Cone.kappa (asCone D) 0 = 16*p-52/75 ∧
    ∃ (T : ℝ) (Y : ℝ → Vec 2), 0 < T ∧ Y 0 = 0 ∧ Cone.Flow (asCone D) T Y ∧
      ∀ E : ℝ, 0 ≤ E → ∃ μ : ℝ, 0 < μ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ μ →
        Flat.Witness.seed ε E ∈ D.chart.source ∧
        Flat.Entry D.flat 1 ε E (Y 0) (Flat.Witness.seed ε E)

end EoS.R5.FermiCore.FlatEmbeddingWitness

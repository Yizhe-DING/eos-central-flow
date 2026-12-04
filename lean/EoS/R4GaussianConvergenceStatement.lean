module

public import EoS.R4GaussianStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss
open Filter Topology

/-- Fixed-window joint convergence for arbitrary grids and bounded, moving seeds. -/
def GaussianConvergence : Prop := ∀ (D : Data) T Y, 0≤T → Flow D T Y →
  ∀ M η : ℝ, 0≤M → 0<η → ∀ ε ν E x : ℕ→ℝ, ∀ k : ℕ→ℕ,
    (∀ n, 0<ε n) → (∀ n, 0≤ν n) → Tendsto ε atTop (𝓝 0) →
    Tendsto (fun n => ν n/ε n) atTop (𝓝 0) →
    (∀ n, 0≤E n ∧ E n≤M ∧ |x n|=Real.sqrt (ε n)*Real.exp (-(E n))) →
    (∀ n, (k n:ℝ)*ε n≤T) →
    Tendsto (fun n => law (k n) (jointExit D (ε n) (ν n) Y (E n) (x n) η (k n))) atTop (𝓝 0)

end EoS.R4.Gauss

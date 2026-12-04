module

public import EoS.DelayGeometry

@[expose] public section
noncomputable section
namespace EoS.NoiseR3

open EoS.Delay

/-- Transverse kicks after each raw gradient step, from the strictly
    subcritical initial point of the first-round delay experiment. -/
def path (ε ν : ℝ) (ξ : ℕ → ℝ) : ℕ → Point
  | 0 => ⟨Real.sqrt ε / 8, 0, -(1/4), 0⟩
  | k+1 =>
    let p := step ε (path ε ν ξ k)
    {p with x := p.x + ν * ξ k}

/-- All bounded innovations with a gap at zero, including each sample path
    of a symmetric two-interval law. Positive reference time starts at 1/4. -/
def TrappingStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1048576 →
  ∀ ξ : ℕ → ℝ, (∀ k, 1/2 ≤ |ξ k| ∧ |ξ k| ≤ 2) →
  ∀ k : ℕ, let y := (path ε (16 * Real.sqrt ε) ξ k).y;
    -(1/2) ≤ y ∧ y ≤ -(1/4) + ε ∧
    (1/4 ≤ (k:ℝ)*ε → 1/8 ≤ |y - projectedY ((k:ℝ)*ε)|)

/-- On a post-activation block [1/2,1+ε], an empirical innovation energy
    already separates the raw orbit from the reference, with no bound on kicks. -/
def BlockStatement : Prop :=
  ∀ N : ℕ, 0 < N → let ε : ℝ := 1 / (2 * N);
    ∀ ξ : ℕ → ℝ, (N:ℝ)/2 ≤ ∑ j ∈ Finset.range N, ξ (N+j)^2 →
    ∃ k : ℕ, N ≤ k ∧ k ≤ 2*N+1 ∧
      1/8 ≤ |(path ε (16 * Real.sqrt ε) ξ k).y - projectedY ((k:ℝ)*ε)|

/-- The selected vanishing noise scales satisfy the logarithmic condition in B. -/
def ScaleStatement : Prop :=
  Filter.Tendsto (fun n : ℕ =>
    let ε : ℝ := 1 / (2 * (n+1:ℕ))
    ε * Real.log (1 / (16 * Real.sqrt ε))) Filter.atTop (nhds 0)

end EoS.NoiseR3

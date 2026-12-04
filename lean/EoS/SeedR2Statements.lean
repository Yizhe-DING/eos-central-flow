module

public import EoS.Statements

@[expose] public section
noncomputable section

namespace EoS.Seed

def h (b x y : ℝ) : ℝ := -y - b * EoS.Delay.s y * x

def loss (b ε x y : ℝ) : ℝ := EoS.Delay.s y * x^2 / 2 + ε * h b x y

def step (b ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - deriv (fun x => loss b ε x p.2) p.1,
   p.2 - deriv (fun y => loss b ε p.1 y) p.2)

/-- v is the signed displacement from the slow graph at the subcritical entry. -/
def orbit (b ε v : ℝ) : ℕ → ℝ × ℝ
  | 0 => (ε * b + v, -(1 / 4))
  | k+1 => step b ε (orbit b ε v k)

/-- Uniform macroscopic delay on an interval of forcing coefficients and initial
displacements. The raw seed and the displacement from the slow graph at the
first crossing have very different sizes. -/
def ShiftedDelayStatement : Prop :=
  ∀ (b : ℝ), 1 ≤ b → b ≤ 2 →
    (deriv (fun x => h b x 0) 0 = -2*b) ∧
    (∀ ε y : ℝ, (step b ε (ε*b,y)).1 = ε*b) ∧
    ∀ (N : ℕ), 64 ≤ N → ∀ v : ℝ,
      let ε := EoS.Delay.εN N
      let z := orbit b ε v
      0 < |v| → |v| ≤ Real.sqrt ε / 8 →
      (∃ j : ℕ, 8*N ≤ j ∧ j ≤ 17*N ∧ (∀ i < j, (z i).2 < 0) ∧ 0 ≤ (z j).2 ∧
        ε/2 ≤ |(z j).1| ∧ |(z j).1| ≤ 5*ε/2 ∧
        0 ≤ ε * Real.log (Real.sqrt ε / |(z j).1|) ∧
        ε * Real.log (Real.sqrt ε / |(z j).1|) ≤ 2 * Real.sqrt ε) ∧
      (∀ k : ℕ, 8*N ≤ k → k ≤ 18*N →
        0 < |(z k).1 - ε*b| ∧ |(z k).1 - ε*b| ≤ (3/4:ℝ)^N * (Real.sqrt ε/8)) ∧
      (∀ k : ℕ, 17*N ≤ k → k ≤ 18*N →
        1/128 ≤ (z k).2 - EoS.Delay.projectedY ((k:ℝ)*ε))

/-- The first recovery event in the original feedback model. The relative
errors give the leading constants when D grows and εD tends to zero. -/
def SharpRecoveryStatement : Prop :=
  ∀ ε x₀ : ℝ, 0 < ε → x₀ ≠ 0 →
    let A := Real.sqrt ε / 2
    let D := Real.log (A / |x₀|)
    let z := EoS.Delay.thresholdOrbit ε x₀
    1 ≤ D → ε * D ≤ 1/1024 → ∃ K : ℕ,
      (∀ i < K, |(z i).x| < A) ∧ A ≤ |(z K).x| ∧
      |ε*(K:ℝ)^2/(2*D) - 1| ≤ 3/D + 250*Real.sqrt (ε*D) ∧
      |(z K).y/(ε*(K:ℝ)) - 1| ≤ 4/D

end EoS.Seed

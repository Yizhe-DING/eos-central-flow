module

public import EoS.R3KrylovStatement

@[expose] public section
noncomputable section
namespace EoS.R3.TraceCoupling

open Krylov
variable {r : ℕ}

def beta (r : ℕ) (μ : ℝ) := 1+r*μ
def mass (a : Vec r) := ∑ i, (a i)^2
def driveμ (μ : ℝ) (a : Vec r) (i j : Fin r) :=
  drive a i j - (if i=j then μ*mass a else 0)

def Solvesμ (μ : ℝ) (a : ℝ → Vec r) (U : ℝ → Mat r) : Prop :=
  ∀ t, (U t).IsSymm ∧
    (∀ i, HasDerivAt (fun s => a s i) ((U t).mulVec (a t) i) t) ∧
    ∀ i j, HasDerivAt (fun s => U s i j) (driveμ μ (a t) i j) t

def metricEnergy (μ : ℝ) (a : Vec r) (U : Mat r) :=
  energy a U - μ/(2*beta r μ)*U.trace^2

def corrected (μ : ℝ) (a : Vec r) (U : Mat r) :=
  metricEnergy μ a U - (2/beta r μ)*Real.log |W a U|

def MechanismStatement : Prop := ∀ (r : ℕ) (μ : ℝ) (a : ℝ → Vec r) (U : ℝ → Mat r),
  Solvesμ μ a U → ∀ t,
    HasDerivAt (fun s => W (a s) (U s)) ((U t).trace*W (a t) (U t)) t ∧
    (W (a t) (U t) ≠ 0 → HasDerivAt (fun s => integral (a s) (U s))
      (-μ*mass (a t)*(U t).trace) t)

def FirstIntegralStatement : Prop := ∀ (r : ℕ) (μ : ℝ), 0 < beta r μ →
  ∀ (a : ℝ → Vec r) (U : ℝ → Mat r), Solvesμ μ a U → W (a 0) (U 0) ≠ 0 →
    ∀ t, W (a t) (U t) ≠ 0 ∧ corrected μ (a t) (U t) = corrected μ (a 0) (U 0)

def BoundedAverageStatement : Prop := ∀ (r : ℕ) (μ : ℝ), 0 < beta r μ →
  ∀ (a : ℝ → Vec r) (U : ℝ → Mat r), Solvesμ μ a U → W (a 0) (U 0) ≠ 0 →
  ∃ K : ℝ, 0 < K ∧
    (∀ t, 1/K ≤ |W (a t) (U t)| ∧ (∀ i, |a t i| ≤ K) ∧ (∀ i j, |U t i j| ≤ K)) ∧
    ∀ T : ℝ, 0 < T → ∀ i j,
      |(∫ s in (0:ℝ)..T, a s i*a s j)/T - (if i=j then 2/beta r μ else 0)| ≤ K/T

/-- At μ=3/10, the rank-one scalar feedback with positive target admits
    a constant all-time cyclic orbit. -/
def WitnessStatement : Prop :=
  ∃ (a : ℝ → Vec 1) (U : ℝ → Mat 1),
    Solvesμ (3/10) a U ∧ 0 < beta 1 (3/10) ∧ W (a 0) (U 0) ≠ 0

def ExistenceStatement : Prop := ∀ (r : ℕ) (μ : ℝ), 0 < beta r μ →
  ∀ (b : Vec r) (M : Mat r), M.IsSymm →
  ∃ (a : ℝ → Vec r) (U : ℝ → Mat r), Solvesμ μ a U ∧ a 0=b ∧ U 0=M

end EoS.R3.TraceCoupling

module

public import EoS.Prelude
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
noncomputable section
namespace EoS.R3.Krylov

abbrev Vec (r : ℕ) := Fin r → ℝ
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

def drive {r : ℕ} (a : Vec r) (i j : Fin r) : ℝ :=
  (if i=j then 2 else 0)-a i*a j

def Solves {r : ℕ} (a : ℝ → Vec r) (U : ℝ → Mat r) : Prop :=
  ∀ t, (U t).IsSymm ∧
    (∀ i, HasDerivAt (fun s => a s i) ((U t).mulVec (a t) i) t) ∧
    ∀ i j, HasDerivAt (fun s => U s i j) (drive (a t) i j) t

def vector {r : ℕ} (a : Vec r) (U : Mat r) : ℕ → Vec r
  | 0 => a
  | j+1 => U.mulVec (vector a U j)

def frame {r : ℕ} (a : Vec r) (U : Mat r) : Mat r :=
  fun i j => vector a U j.val i

def W {r : ℕ} (a : Vec r) (U : Mat r) : ℝ := (frame a U).det

def energy {r : ℕ} (a : Vec r) (U : Mat r) : ℝ :=
  ((∑ i, (a i)^2) + ∑ i, ∑ j, (U i j)^2)/2

def integral {r : ℕ} (a : Vec r) (U : Mat r) : ℝ :=
  energy a U - 2*Real.log |W a U|

def DeterminantStatement : Prop := ∀ (r : ℕ) (a : ℝ → Vec r) (U : ℝ → Mat r),
  Solves a U → ∀ t, HasDerivAt (fun s => W (a s) (U s)) ((U t).trace*W (a t) (U t)) t

def EnergyStatement : Prop := ∀ (r : ℕ) (a : ℝ → Vec r) (U : ℝ → Mat r),
  Solves a U → ∀ t, HasDerivAt (fun s => energy (a s) (U s)) (2*(U t).trace) t

def ConservationStatement : Prop := ∀ (r : ℕ) (a : ℝ → Vec r) (U : ℝ → Mat r),
  Solves a U → W (a 0) (U 0) ≠ 0 → ∀ t, W (a t) (U t) ≠ 0 ∧
    integral (a t) (U t) = integral (a 0) (U 0)

def BoundedAverageStatement : Prop := ∀ (r : ℕ) (a : ℝ → Vec r) (U : ℝ → Mat r),
  Solves a U → W (a 0) (U 0) ≠ 0 → ∃ K : ℝ, 0 < K ∧
    (∀ t, 1/K ≤ |W (a t) (U t)| ∧ (∀ i, |a t i| ≤ K) ∧ (∀ i j, |U t i j| ≤ K)) ∧
    ∀ T : ℝ, 0 < T → ∀ i j,
      |(∫ s in (0:ℝ)..T, a s i*a s j)/T - (if i=j then 2 else 0)| ≤ 2*K/T

def RankOneWitnessStatement : Prop := ∃ (a : ℝ → Vec 1) (U : ℝ → Mat 1),
  Solves a U ∧ W (a 0) (U 0) ≠ 0

/-- Geometric meaning of typicality inside the space of symmetric initial data. -/
def TypicalStatement : Prop := ∀ r : ℕ,
  IsOpen {p : Vec r × {m : Mat r // m.IsSymm} | W p.1 p.2.val ≠ 0} ∧
  Dense {p : Vec r × {m : Mat r // m.IsSymm} | W p.1 p.2.val ≠ 0}

/-- Existence is separate from the bounds for any given all-time solution. -/
def ExistenceStatement : Prop := ∀ (r : ℕ) (b : Vec r) (M : Mat r),
  M.IsSymm → ∃ (a : ℝ → Vec r) (U : ℝ → Mat r), Solves a U ∧ a 0=b ∧ U 0=M

end EoS.R3.Krylov

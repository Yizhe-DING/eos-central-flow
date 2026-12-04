module

public import EoS.R3DoubleEntryStatement

@[expose] public section
noncomputable section
namespace EoS.R3.DoubleTracking

open EoS.TwoModeData EoS.R3.DoubleEntry

/-- The fixed seed consists of an amplitude and a scaled symmetric displacement.
    Entries are ordered (11,12,22). -/
def cyclic (a : Normal) (U : Sym) :=
  a.1*(U.2.1*a.1+U.2.2*a.2)-a.2*(U.1*a.1+U.2.1*a.2) ≠ 0

def initial (δ : ℝ) (a : Normal) (U : Sym) : State :=
  ((δ*a.1,δ*a.2),δ*(U.1+U.2.2)/2,δ*(U.1-U.2.2)/2,δ*U.2.1)

def orbit (δ : ℝ) (a : Normal) (U : Sym) : ℕ → State
  | 0 => initial δ a U
  | k+1 => DoubleEntry.step (δ^2) (orbit δ a U k)

def size₁ (p : State) := |p.1.1|+|p.1.2|+|p.2.1|+|p.2.2.1|+|p.2.2.2|
def component (x : Normal) (i : Fin 2) : ℝ := if i=0 then x.1 else x.2

def TrackingStatement : Prop := ∀ a U, cyclic a U → ∀ T : ℝ, 0 ≤ T →
  ∃ K : ℝ, 0 < K ∧ ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ ≤ η →
    (∀ k : ℕ, (k:ℝ)*δ^2 ≤ T → size₁ (orbit δ a U k) ≤ K*δ) ∧
    ∀ k N : ℕ, 0 < N → ((k:ℝ)+N)*δ^2 ≤ T → ∀ i j : Fin 2,
      |(∑ m ∈ Finset.range N, component (orbit δ a U (k+m)).1 i *
          component (orbit δ a U (k+m)).1 j)/((N:ℝ)*δ^2) -
        (if i=j then 2 else 0)| ≤ K*(δ + 1/((N:ℝ)*δ))

def WitnessStatement : Prop := cyclic (1,1) (1,0,-1) ∧
  ∀ δ : ℝ, 0 < δ → psi (initial δ (1,1) (1,0,-1)).2 = scale δ (1,0,-1) ∧
    (initial δ (1,1) (1,0,-1)).1 = (δ,δ)

end EoS.R3.DoubleTracking

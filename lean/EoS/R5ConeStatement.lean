module
public import EoS.R5RobustFlat

/-! Slaved cones and the bounded-depth claims in R5-04. The numerical size
bounds and the existence of derivatives are tested on cone slices. No choice
of an orientation of the top eigenline is required. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone
open Flat (Vec Pt)
variable {m q : ℕ}

def scale (D : Flat.Data m q) (ε : ℝ) (y : Vec m) (ξ : Vec (q+1)) :=
  ε + (inner ℝ (D.v y) ξ)^2

def InCone (D : Flat.Data m q) (K r ε : ℝ) (y : Vec m) (ξ : Vec (q+1)) : Prop :=
  ‖ξ‖ ≤ r ∧ 0 ≤ ε ∧ ε ≤ r ∧ ‖Flat.perp D y ξ‖ ≤ K * scale D ε y ξ

def flip (D : Flat.Data m q) (y : Vec m) (ξ : Vec (q+1)) :=
  Flat.perp D y ξ - inner ℝ (D.v y) ξ • D.v y

/-- Only the normal derivative of the valley error differs in the two tests. -/
inductive FiberBound where
  | isotropic
  | split

def FiberBound.holds (mode : FiberBound) (D : Flat.Data m q) (y : Vec m) (C weight : ℝ)
    (L : Vec (q+1) →L[ℝ] Vec m) : Prop :=
  match mode with
  | .isotropic => ‖L‖ ≤ C * weight
  | .split => ‖L (D.v y)‖ ≤ C * weight ∧ ∀ u, inner ℝ (D.v y) u = 0 →
                ‖L u‖ ≤ C * Real.sqrt weight * ‖u‖

structure PointBounds (mode : FiberBound) (D : Flat.Data m q)
    (ρ : ℝ → Pt m q → Pt m q) (V : Set (Vec m)) (K r C ε : ℝ)
    (y : Vec m) (ξ : Vec (q+1)) : Prop where
  size : ‖(ρ ε (y,ξ)).1‖ ≤ C * scale D ε y ξ * Real.sqrt (scale D ε y ξ)
  parity : ‖(ρ ε (y,ξ)).1 + (ρ ε (y,flip D y ξ)).1‖ ≤ C * (scale D ε y ξ)^2
  fiber : ∃ L, HasFDerivWithinAt (fun η => (ρ ε (y,η)).1) L
    {η | InCone D K r ε y η} ξ ∧ mode.holds D y C (scale D ε y ξ) L
  base : ∃ L : Vec m →L[ℝ] Vec m, HasFDerivWithinAt (fun z => (ρ ε (z,ξ)).1) L
    {z | z ∈ V ∧ InCone D K r ε z ξ} y ∧
    ‖L‖ ≤ C * scale D ε y ξ * Real.sqrt (scale D ε y ξ)
  critical : |inner ℝ (D.v y) (ρ ε (y,ξ)).2| ≤ C * (scale D ε y ξ)^2
  stable : ‖Flat.perp D y (ρ ε (y,ξ)).2‖ ≤ C * scale D ε y ξ * Real.sqrt (scale D ε y ξ)

def AdmissibleFor (mode : FiberBound) (D : Flat.Data m q) (ρ : ℝ → Pt m q → Pt m q) : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∀ y₀ ∈ D.openSet, ∃ V : Set (Vec m), IsOpen V ∧ y₀ ∈ V ∧
    V ⊆ D.openSet ∧ ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ y ∈ V, ∀ ξ ε, InCone D K r ε y ξ → PointBounds mode D ρ V K r C ε y ξ

/-- The isotropic fiber bound as requested in R5-04 §3. -/
def ConeAdmissible := @AdmissibleFor m q .isotropic

/-- The directional repair allows the derivative of the mixed term xw in w. -/
def SplitAdmissible := @AdmissibleFor m q .split

structure Data (m q : ℕ) where
  flat : Flat.Data m q
  metric : Robust.Metric m flat.openSet
  remainder : ℝ → Pt m q → Pt m q

/-- The frozen metric and observables use only the underlying flat and metric
data. Zero here is solely the remainder of this reference step. -/
def reference (D : Data m q) : Robust.Data m q :=
  ⟨D.flat, D.metric, fun _ _ => 0, Robust.zero_admissible D.flat⟩

abbrev Flow (D : Data m q) := Robust.Flow (reference D)
abbrev action (D : Data m q) := Robust.action (reference D)
abbrev kappa (D : Data m q) := Robust.kappa (reference D)
abbrev sigma2 (D : Data m q) := Robust.sigma2 (reference D)

def step (D : Data m q) (ε : ℝ) (p : Pt m q) : Pt m q :=
  Robust.step (reference D) ε p + D.remainder ε p

abbrev Class := ∀ {m q : ℕ}, Data m q → Prop

def TrackingBoundedStatement (A : Class) : Prop := ∀ m q : ℕ, 1 ≤ m → ∀ (D : Data m q), A D → ∀ T Y,
  0 ≤ T → Flow D T Y → ∀ B M : ℝ, 0 ≤ B → 0 ≤ M →
  ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E p, 0 < ε → ε ≤ μ →
  0 ≤ E → E ≤ M → Flat.Entry D.flat B ε E (Y 0) p →
  ∀ k : ℕ, k*ε ≤ T →
    let z := (step D ε)^[k] p
    z.1 ∈ D.flat.openSet ∧ ‖z.1-Y (k*ε)‖ + ‖z.2‖ ≤ C*Real.sqrt (ε*(1+E))

def DriftStatement (A : Class) : Prop := ∀ m q : ℕ, 1 ≤ m → ∀ (D : Data m q), A D → ∀ T Y,
  0 ≤ T → Flow D T Y → ∀ B M : ℝ, 0 ≤ B → 0 ≤ M →
  ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E p, 0 < ε → ε ≤ μ →
  0 ≤ E → E ≤ M → Flat.Entry D.flat B ε E (Y 0) p →
  ∀ k : ℕ, k*ε ≤ T →
    let z := (step D ε)^[k] p
    0 < Flat.amplitude D.flat ε z ∧
    |action D ε z - action D ε p * Real.exp (∫ t in (0:ℝ)..(k*ε), kappa D (Y t))|
      ≤ C*Real.sqrt ε

/-- Bilinear form of the full normal covariance of the displacement from the actual footpoint, in the normal frame.
The bound tends to zero if L√ε → ∞ and Lε → 0. -/
def CovarianceStatement (A : Class) : Prop := ∀ m q : ℕ, 1 ≤ m → ∀ (D : Data m q), A D → ∀ T Y,
  0 ≤ T → Flow D T Y → ∀ B M : ℝ, 0 ≤ B → 0 ≤ M →
  ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E p, 0 < ε → ε ≤ μ →
  0 ≤ E → E ≤ M → Flat.Entry D.flat B ε E (Y 0) p →
  ∀ k L : ℕ, 0 < L → ((k+L : ℕ) : ℝ)*ε ≤ T →
  ∀ u w : Vec (q+1), ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
    let y := Y (k*ε)
    let moment := ∑ j ∈ Finset.range L,
      let ξ := ((step D ε)^[k+j] p).2
      inner ℝ u ξ * inner ℝ w ξ
    |moment/(L*ε) - sigma2 D y * inner ℝ u (D.flat.v y) * inner ℝ w (D.flat.v y)|
       ≤ C * (Real.sqrt ε + 1/(L*Real.sqrt ε) + L*ε)

/-- The three conclusions in R5-03 §2 on the same class of maps. -/
def CoreFor (A : Class) : Prop := TrackingBoundedStatement A ∧ DriftStatement A ∧ CovarianceStatement A


def CoreStatement := CoreFor (fun D => ConeAdmissible D.flat D.remainder)
def SplitCoreStatement := CoreFor (fun D => SplitAdmissible D.flat D.remainder)

/-- The width can absorb the stable forcing and is uniform in the tube radius.
The loss, compact flow arc and the bounded entry constants precede its choice. -/
def InvarianceStatement (A : Class) : Prop :=
  ∀ m q : ℕ, 1 ≤ m → ∀ (D : Data m q), A D → ∀ T Y, 0 ≤ T → Flow D T Y →
  ∀ B M : ℝ, 0 ≤ B → 0 ≤ M → ∃ K : ℝ, B ≤ K ∧ ∀ r : ℝ, 0 < r →
  ∃ μ : ℝ, 0 < μ ∧ ∀ ε E p, 0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M →
    Flat.Entry D.flat B ε E (Y 0) p → ∀ k : ℕ, k*ε ≤ T →
    let z := (step D ε)^[k] p
    z.1 ∈ D.flat.openSet ∧ InCone D.flat K r ε z.1 z.2

end EoS.R5.Cone

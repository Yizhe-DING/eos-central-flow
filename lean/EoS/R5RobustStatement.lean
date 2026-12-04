module

public import EoS.R5FlatStatement

/- Target: freeze the bounded-depth claims in R5-02 §7 and R5-03 §2.
   This file defines propositions. Their proofs are separate deliverables. -/
@[expose] public section
noncomputable section
open scoped ContDiff

namespace EoS.R5.Flat

/-- Bounded-depth variant of the frozen tracking target (R5-02 §7). -/
def TrackingBoundedStatement : Prop := ∀ m q : ℕ, 1 ≤ m → ∀ (D : Data m q) T Y,
  0 ≤ T → Flow D T Y → ∀ B M : ℝ, 0 ≤ B → 0 ≤ M →
  ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E p, 0 < ε → ε ≤ μ →
  0 ≤ E → E ≤ M → Entry D B ε E (Y 0) p →
  ∀ k : ℕ, k*ε ≤ T →
    let z := (gd D ε)^[k] p
    z.1 ∈ D.openSet ∧ ‖z.1-Y (k*ε)‖ + ‖z.2‖ ≤ C*Real.sqrt (ε*(1+E))

end EoS.R5.Flat

namespace EoS.R5.Robust

open Flat (Vec Pt)
variable {m q : ℕ}

/-- The matrix is represented by its Euclidean Riesz operator. -/
structure Metric (m : ℕ) (U : Set (Vec m)) where
  gram : Vec m → Vec m ≃L[ℝ] Vec m
  smooth : ContDiffOn ℝ ∞ (fun y => (gram y).toContinuousLinearMap) U
  symm : ∀ y ∈ U, ∀ u v, inner ℝ u (gram y v) = inner ℝ (gram y u) v
  pos : ∀ y ∈ U, ∀ u ≠ 0, 0 < inner ℝ u (gram y u)

variable {U : Set (Vec m)}

def metricGrad (G : Metric m U) (f : Vec m → ℝ) (y : Vec m) : Vec m :=
  (G.gram y).symm (Flat.grad f y)

def pairing (G : Metric m U) (y u v : Vec m) : ℝ := inner ℝ u (G.gram y v)

/-- The Koszul formula on the constant vector field u, with its index raised. -/
def christoffelDiag (G : Metric m U) (y u : Vec m) : Vec m :=
  let dGu := fderiv ℝ (fun z => G.gram z u) y u
  let dGuu := Flat.grad (fun z => pairing G z u u) y
  (G.gram y).symm (dGu - (1/2 : ℝ) • dGuu)

def metricHessDiag (G : Metric m U) (f : Vec m → ℝ) (y u : Vec m) : ℝ :=
  Flat.hess f y u u - fderiv ℝ f y (christoffelDiag G y u)

/-- In an oriented eigenline chart the odd term is x times a smooth vector.
Writing it as a linear map applied to the spectral projection also covers a
nonorientable top eigenline and the unsigned axis stored by Flat.Data. -/
def Admissible (D : Flat.Data m q) (ρ : ℝ → Pt m q → Pt m q) : Prop :=
  ∀ y₀ ∈ D.openSet, ∃ V : Set (Vec m), IsOpen V ∧ y₀ ∈ V ∧ V ⊆ D.openSet ∧
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∃ A : (Pt m q × ℝ) → (Vec (q+1) →L[ℝ] Vec m),
      ContDiffOn ℝ ∞ A ((V ×ˢ Metric.ball 0 r) ×ˢ Set.Ioo (-r) r) ∧
      ∀ y ∈ V, ∀ ξ : Vec (q+1), ‖ξ‖ ≤ r → ∀ ε : ℝ, 0 ≤ ε → ε ≤ r →
        let p := (y,ξ)
        let scale := ε + ‖ξ‖^2
        let x := inner ℝ (D.v y) ξ
        ‖A (p,ε)‖ ≤ C*scale ∧
        ‖(ρ ε p).1 - A (p,ε) (x • D.v y)‖ ≤ C*scale^2 ∧
        |inner ℝ (D.v y) (ρ ε p).2| ≤ C*scale^2 ∧
        ‖Flat.perp D y (ρ ε p).2‖ ≤ C*scale*Real.sqrt scale

structure Data (m q : ℕ) where
  flat : Flat.Data m q
  metric : Metric m flat.openSet
  remainder : ℝ → Pt m q → Pt m q
  admissible : Admissible flat remainder

def slope (D : Data m q) (y : Vec m) : ℝ :=
  let a := metricGrad D.metric D.flat.s y
  Real.sqrt (pairing D.metric y a a)

def b (D : Data m q) (y : Vec m) : ℝ :=
  - pairing D.metric y (metricGrad D.metric D.flat.s y)
      (metricGrad D.metric (Flat.hV D.flat) y)

def sigma2 (D : Data m q) (y : Vec m) : ℝ := 2 * b D y / (slope D y)^2

def flowField (D : Data m q) (y : Vec m) : Vec m :=
  -metricGrad D.metric (Flat.hV D.flat) y - (sigma2 D y/2) • metricGrad D.metric D.flat.s y

def Flow (D : Data m q) (T : ℝ) (Y : ℝ → Vec m) : Prop :=
  ∀ t ∈ Set.Icc 0 T, Y t ∈ D.flat.openSet ∧ D.flat.s (Y t) = 2 ∧
    0 < slope D (Y t) ∧ 0 < sigma2 D (Y t) ∧
    HasDerivWithinAt Y (flowField D (Y t)) (Set.Icc 0 T) t

def kappa (D : Data m q) (y : Vec m) : ℝ :=
  let n := (slope D y)⁻¹ • metricGrad D.metric D.flat.s y
  sigma2 D y * ((slope D y)^2 - metricHessDiag D.metric D.flat.s y n / 2 +
    8 * Flat.psiEff D.flat y - 18 * (Flat.phi D.flat y)^2) -
    metricHessDiag D.metric (Flat.hV D.flat) y n +
    fderiv ℝ (fun z => Real.log (slope D z)) y (flowField D y)

def step (D : Data m q) (ε : ℝ) (p : Pt m q) : Pt m q :=
  (p.1 - metricGrad D.metric (fun y => Flat.loss D.flat ε (y,p.2)) p.1 + (D.remainder ε p).1,
   p.2 - Flat.grad (fun ξ => Flat.loss D.flat ε (p.1,ξ)) p.2 + (D.remainder ε p).2)

def action (D : Data m q) (ε : ℝ) (p : Pt m q) : ℝ :=
  let β := b D p.1
  let d := (slope D p.1)^2
  let u := (D.flat.s p.1 - 2)/Real.sqrt ε
  let ℓ := Real.log (Flat.amplitude D.flat ε p/Real.sqrt ε)
  R3.Action.area β d (u^2/2 + R3.Action.V β d ℓ)

def TrackingBoundedStatement : Prop := ∀ m q : ℕ, 1 ≤ m → ∀ (D : Data m q) T Y,
  0 ≤ T → Flow D T Y → ∀ B M : ℝ, 0 ≤ B → 0 ≤ M →
  ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E p, 0 < ε → ε ≤ μ →
  0 ≤ E → E ≤ M → Flat.Entry D.flat B ε E (Y 0) p →
  ∀ k : ℕ, k*ε ≤ T →
    let z := (step D ε)^[k] p
    z.1 ∈ D.flat.openSet ∧ ‖z.1-Y (k*ε)‖ + ‖z.2‖ ≤ C*Real.sqrt (ε*(1+E))

def DriftStatement : Prop := ∀ m q : ℕ, 1 ≤ m → ∀ (D : Data m q) T Y,
  0 ≤ T → Flow D T Y → ∀ B M : ℝ, 0 ≤ B → 0 ≤ M →
  ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E p, 0 < ε → ε ≤ μ →
  0 ≤ E → E ≤ M → Flat.Entry D.flat B ε E (Y 0) p →
  ∀ k : ℕ, k*ε ≤ T →
    let z := (step D ε)^[k] p
    0 < Flat.amplitude D.flat ε z ∧
    |action D ε z - action D ε p * Real.exp (∫ t in (0:ℝ)..(k*ε), kappa D (Y t))|
      ≤ C*Real.sqrt ε

/-- Bilinear form of the full normal covariance in fixed normal coordinates.
The bound tends to zero if L√ε → ∞ and Lε → 0. -/
def CovarianceStatement : Prop := ∀ m q : ℕ, 1 ≤ m → ∀ (D : Data m q) T Y,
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
def CoreStatement : Prop := TrackingBoundedStatement ∧ DriftStatement ∧ CovarianceStatement

end EoS.R5.Robust


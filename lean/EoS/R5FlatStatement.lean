module

public import EoS.R3ActionStatement
public import Mathlib.Analysis.InnerProductSpace.PiL2

/- R5-01. The first coordinate is the valley coordinate. -/
@[expose] public section
noncomputable section
open scoped ContDiff
namespace EoS.R5.Flat

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Pt (m q : ℕ) := Vec m × Vec (q+1)

/-- Euclidean Riesz representative of the derivative in the Cartesian basis. -/
def grad {d} (f : Vec d → ℝ) (z : Vec d) : Vec d :=
  WithLp.toLp 2 (fun i => fderiv ℝ f z (EuclideanSpace.single i 1))

def hess {d} (f : Vec d → ℝ) (p u w : Vec d) : ℝ :=
  fderiv ℝ (fun z => fderiv ℝ f z u) p w

def normalBlock {m q} (g : Pt m q → ℝ) (y : Vec m) (w : Vec (q+1)) :=
  grad (fun z => fderiv ℝ (fun x => g (y,x)) z w) 0

/-- A local description along any compact flow arc. The stable modes may cross.
The sign of v is immaterial, so it need not extend as a continuous orientation. -/
structure Data (m q : ℕ) where
  g : Pt m q → ℝ
  h : Pt m q → ℝ
  openSet : Set (Vec m)
  isOpen : IsOpen openSet
  smoothG : ContDiff ℝ ∞ g
  smoothH : ContDiff ℝ ∞ h
  s : Vec m → ℝ
  smoothS : ContDiffOn ℝ ∞ s openSet
  v : Vec m → Vec (q+1)
  gap : ℝ
  gap_pos : 0 < gap
  gap_le_one : gap ≤ 1
  flat : ∀ y ∈ openSet, g (y,0) = 0 ∧ grad (fun z => g (y,z)) 0 = 0
  unit : ∀ y ∈ openSet, ‖v y‖ = 1
  eig : ∀ y ∈ openSet, normalBlock g y (v y) = s y • v y
  top_sep : ∀ y ∈ openSet, 2-gap < s y
  stable : ∀ y ∈ openSet, ∀ w, inner ℝ (v y) w = 0 →
    gap * ‖w‖^2 ≤ inner ℝ (normalBlock g y w) w ∧
      inner ℝ (normalBlock g y w) w ≤ (2-gap) * ‖w‖^2

variable {m q : ℕ}

def hV (D : Data m q) (y : Vec m) := D.h (y,0)
def slope (D : Data m q) (y : Vec m) := ‖grad D.s y‖
def b (D : Data m q) (y : Vec m) := -inner ℝ (grad D.s y) (grad (hV D) y)
def sigma2 (D : Data m q) (y : Vec m) := 2 * b D y / (slope D y)^2
def flowField (D : Data m q) (y : Vec m) :=
  -grad (hV D) y - (sigma2 D y / 2) • grad D.s y
def perp (D : Data m q) (y : Vec m) (w : Vec (q+1)) :=
  w - inner ℝ (D.v y) w • D.v y

/-- The Cartesian vector representing D³g[v,v,·] at zero normal displacement. -/
def cubicVector (D : Data m q) (y : Vec m) :=
  grad (fun z => hess (fun x => D.g (y,x)) z (D.v y) (D.v y)) 0
def phi (D : Data m q) (y : Vec m) := inner ℝ (cubicVector D y) (D.v y) / 6
def psiEff (D : Data m q) (y : Vec m) :=
  let ψ := (deriv^[4] (fun t : ℝ => D.g (y,t • D.v y))) 0 / 24
  let a := (1/2 : ℝ) • perp D y (cubicVector D y)
  -- The full normal Hessian is positive definite on openSet. On v-perp
  -- this inverse agrees with the inverse of the stable block, also for q=0.
  ψ - inner ℝ a (Function.invFun (normalBlock D.g y) a) / 2
def kappa (D : Data m q) (y : Vec m) :=
  let n := (slope D y)⁻¹ • grad D.s y
  sigma2 D y * ((slope D y)^2 - hess D.s y n n / 2 +
    8*psiEff D y - 18*(phi D y)^2) - hess (hV D) y n n +
    fderiv ℝ (fun z => Real.log (slope D z)) y (flowField D y)

def Flow (D : Data m q) (T : ℝ) (Y : ℝ → Vec m) : Prop :=
  ∀ t ∈ Set.Icc 0 T, Y t ∈ D.openSet ∧ D.s (Y t) = 2 ∧
    0 < slope D (Y t) ∧ 0 < sigma2 D (Y t) ∧
    HasDerivWithinAt Y (flowField D (Y t)) (Set.Icc 0 T) t

def loss (D : Data m q) (ε : ℝ) (p : Pt m q) := D.g p + ε*D.h p
def gd (D : Data m q) (ε : ℝ) (p : Pt m q) : Pt m q :=
  (p.1-grad (fun y => loss D ε (y,p.2)) p.1,
   p.2-grad (fun x => loss D ε (p.1,x)) p.2)
def amplitude (D : Data m q) (ε : ℝ) (p : Pt m q) :=
  let hx := grad (fun x => D.h (p.1,x)) 0
  |inner ℝ (D.v p.1) p.2 + ε*inner ℝ (D.v p.1) hx/D.s p.1|

/-- A bounded scaled entry offset, and an O(ε) initial stable displacement
with arbitrary direction. Both constants may be chosen before ε and E. -/
def Entry (D : Data m q) (B ε E : ℝ) (y₀ : Vec m) (p : Pt m q) : Prop :=
  p.1 ∈ D.openSet ∧ ‖p.1-y₀‖ ≤ B*Real.sqrt ε ∧
  ‖perp D p.1 p.2‖ ≤ B*ε ∧ amplitude D ε p = Real.sqrt ε * Real.exp (-E)

def action (D : Data m q) (ε : ℝ) (p : Pt m q) :=
  let β := b D p.1
  let d := (slope D p.1)^2
  let u := (D.s p.1-2)/Real.sqrt ε
  let ℓ := Real.log (amplitude D ε p / Real.sqrt ε)
  R3.Action.area β d (u^2/2 + R3.Action.V β d ℓ)

def TrackingStatement : Prop := ∀ m q : ℕ, 1 ≤ m → ∀ (D : Data m q) T Y,
  0 ≤ T → Flow D T Y → ∀ B θ : ℝ, 0 ≤ B → 0 < θ → θ < 3/2 →
  ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E p, 0 < ε → ε ≤ μ →
  0 ≤ E → E ≤ θ * Real.log (1/ε) → Entry D B ε E (Y 0) p →
  ∀ k : ℕ, k*ε ≤ T →
    let z := (gd D ε)^[k] p
    z.1 ∈ D.openSet ∧ ‖z.1-Y (k*ε)‖ + ‖z.2‖ ≤ C*Real.sqrt (ε*(1+E))

def DriftStatement : Prop := ∀ m q : ℕ, 1 ≤ m → ∀ (D : Data m q) T Y,
  0 ≤ T → Flow D T Y → ∀ B M : ℝ, 0 ≤ B → 0 ≤ M →
  ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E p, 0 < ε → ε ≤ μ →
  0 ≤ E → E ≤ M → Entry D B ε E (Y 0) p →
  ∀ k : ℕ, k*ε ≤ T →
    let z := (gd D ε)^[k] p
    0 < amplitude D ε z ∧
    |action D ε z - action D ε p * Real.exp (∫ t in (0:ℝ)..(k*ε), kappa D (Y t))|
      ≤ C*Real.sqrt ε

/-- Bilinear form of the full normal covariance in fixed ambient coordinates.
The bound tends to zero if L√ε → ∞ and Lε → 0. -/
def CovarianceStatement : Prop := ∀ m q : ℕ, 1 ≤ m → ∀ (D : Data m q) T Y,
  0 ≤ T → Flow D T Y → ∀ B M : ℝ, 0 ≤ B → 0 ≤ M →
  ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E p, 0 < ε → ε ≤ μ →
  0 ≤ E → E ≤ M → Entry D B ε E (Y 0) p →
  ∀ k L : ℕ, 0 < L → ((k+L : ℕ) : ℝ)*ε ≤ T →
  ∀ u w : Vec (q+1), ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
    let y := Y (k*ε)
    let moment := ∑ j ∈ Finset.range L,
      let ξ := ((gd D ε)^[k+j] p).2
      inner ℝ u ξ * inner ℝ w ξ
    |moment/(L*ε) - sigma2 D y * inner ℝ u (D.v y) * inner ℝ w (D.v y)|
       ≤ C * (Real.sqrt ε + 1/(L*Real.sqrt ε) + L*ε)

namespace Witness

def vec2 (x y : ℝ) : Vec 2 := WithLp.toLp 2 ![x,y]
def vec3 (x y z : ℝ) : Vec 3 := WithLp.toLp 2 ![x,y,z]

def sharp (y : Vec 2) := 2+y 0+(y 0)^2+y 0*y 1+(y 1)^2
def axis (y : Vec 2) := vec3 (Real.cos (y 1)) (Real.sin (y 1)) 0
def stableOne (y : Vec 2) := vec3 (-Real.sin (y 1)) (Real.cos (y 1)) 0
def stableTwo := vec3 0 0 1
def potential (p : ℝ) (z : Pt 2 2) :=
  let x := inner ℝ (axis z.1) z.2
  let w := inner ℝ (stableOne z.1) z.2
  let u := inner ℝ stableTwo z.2
  sharp z.1*x^2/2 + w^2/4 + 3*u^2/4 + x^3/10 + p*x^4 +
    x^2*(w+u)/8 + x^6
def tilt (z : Pt 2 2) :=
  let y := z.1
  (-(y 0))-y 1+(y 0)^2/2+inner ℝ (axis y) z.2 + inner ℝ (stableOne y) z.2 +
    2*inner ℝ stableTwo z.2
def seed (ε E : ℝ) : Pt 2 2 :=
  (0, (Real.sqrt ε*Real.exp (-E)-ε/2) • axis 0 + (ε/2) • stableOne 0)

/-- Two specific losses, both with curvature, rotating modes and nonzero drives.
The Hessian on the tangent to the level tests its second fundamental form. -/
def FlatWitnessStatement : Prop := ∀ p : ℝ, p = 1/64 ∨ p = 1/8 →
  ∃ D : Data 2 2, D.g = potential p ∧ D.h = tilt ∧ D.s = sharp ∧ D.v = axis ∧
    D.openSet = Metric.ball 0 (1/16) ∧ D.gap = 1/2 ∧
    (∀ y ξ, 0 ≤ D.g (y,ξ) ∧ (D.g (y,ξ) = 0 ↔ ξ = 0)) ∧
    (∀ y, normalBlock D.g y (stableOne y) = (1/2 : ℝ) • stableOne y ∧
      normalBlock D.g y stableTwo = (3/2 : ℝ) • stableTwo) ∧
    (fderiv ℝ D.v 0 (vec2 0 1) = stableOne 0) ∧
    (phi D 0 = 1/10) ∧ (psiEff D 0 = p-1/48) ∧
    (inner ℝ (cubicVector D 0) (stableOne 0) / 2 = 1/8) ∧
    (inner ℝ (cubicVector D 0) stableTwo / 2 = 1/8) ∧
    (let H := grad (fun ξ => D.h (0,ξ)) 0
     inner ℝ H (axis 0) = 1 ∧ inner ℝ H (stableOne 0) = 1 ∧ inner ℝ H stableTwo = 2) ∧
    grad D.s 0 = vec2 1 0 ∧ sigma2 D 0 = 2 ∧ flowField D 0 = vec2 0 1 ∧
    hess D.s 0 (vec2 1 0) (vec2 1 0) = 2 ∧
    hess D.s 0 (vec2 0 1) (vec2 0 1) = 2 ∧
    hess (hV D) 0 (vec2 1 0) (vec2 1 0) = 1 ∧
    fderiv ℝ (fun y => Real.log (slope D y)) 0 (flowField D 0) = 1 ∧
    kappa D 0 = 16*p-52/75 ∧
    (p = 1/64 → kappa D 0 < 0) ∧ (p = 1/8 → 0 < kappa D 0) ∧
    (∃ (T : ℝ) (Y : ℝ → Vec 2), 0 < T ∧ Y 0 = 0 ∧ Flow D T Y) ∧
    (∀ ε E : ℝ, 0 < ε → 0 ≤ E → Entry D 1 ε E 0 (seed ε E))

/-- Polynomial parabolic cylinder in three ambient Cartesian coordinates.
The two-dimensional chart has induced metric diag(1+u²,1). -/
def embed (y : Vec 2) := vec3 (y 0) (y 1) ((y 0)^2/2)
def conormal (y : Vec 2) := vec3 (-(y 0)) 0 1
def factor (v : ℝ) := 2+v+v^2
def curvedG (z : Vec 3) := factor (z 1) * (z 2-(z 0)^2/2)^2/2
def curvedH (z : Vec 3) := -(z 0) - z 1
def curvedS (y : Vec 2) := factor (y 1)*(1+(y 0)^2)
def inducedGrad (f : Vec 2 → ℝ) (y : Vec 2) :=
  let a := grad f y
  vec2 (a 0/(1+(y 0)^2)) (a 1)
def inducedInner (y a b : Vec 2) := (1+(y 0)^2)*a 0*b 0+a 1*b 1
def curvedSigma (y : Vec 2) :=
  let a := inducedGrad curvedS y
  (-2)*inducedInner y a (inducedGrad (curvedH ∘ embed) y) / inducedInner y a a
def curvedF (y : Vec 2) :=
  -inducedGrad (curvedH ∘ embed) y - (curvedSigma y/2) • inducedGrad curvedS y

/-- Geometry for a future curved-valley theorem. The rank-one Hessian identity
determines its full kernel and the listed sharpness. -/
def CurvedWitnessStatement : Prop :=
  (∀ z, 0 ≤ curvedG z ∧ (curvedG z = 0 ↔ z = embed (vec2 (z 0) (z 1)))) ∧
  (∀ y, grad curvedG (embed y) = 0 ∧ ‖conormal y‖^2 * factor (y 1) = curvedS y ∧
    ∀ w, fderiv ℝ (grad curvedG) (embed y) w =
      (factor (y 1)*inner ℝ (conormal y) w) • conormal y) ∧
  curvedS 0 = 2 ∧ inducedGrad curvedS 0 = vec2 0 1 ∧
  curvedSigma 0 = 2 ∧ curvedF 0 = vec2 1 0 ∧
  (∃ (T : ℝ) (Y : ℝ → Vec 2), 0 < T ∧ Y 0 = 0 ∧
    ∀ t ∈ Set.Icc 0 T, curvedS (Y t) = 2 ∧ 0 < curvedSigma (Y t) ∧
      HasDerivWithinAt Y (curvedF (Y t)) (Set.Icc 0 T) t)

end Witness
end EoS.R5.Flat

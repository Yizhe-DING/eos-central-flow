module

public import EoS.R4TransportStatement
public import EoS.R4ActionJets

@[expose] public section
noncomputable section
namespace EoS.R4
open Set
open scoped ContDiff

abbrev Phase := ℝ × (ℝ × ℝ)
def pr (f : Plane → ℝ) (y : Plane) := fderiv ℝ f y (1,0)
def pz (f : Plane → ℝ) (y : Plane) := fderiv ℝ f y (0,1)
def beta (D : Data) (z : ℝ) := -normalH D z / slope D z
def omega (D : Data) : Set Phase := {p | 0 < beta D p.1 ∧ p.2.1 ≠ 0}
def frozen (D : Data) (p : Phase) :=
  slope D p.1 * R3.Action.envF (beta D p.1) (Real.log p.2.1) p.2.2
def unpack (δ : ℝ) (p : Phase) : Point := ⟨δ*p.2.1,δ*p.2.2,p.1⟩
def pack (δ : ℝ) (p : Point) : Phase := (p.z,p.x/δ,p.r/δ)

/-- Smooth desingularization of the entire simultaneous GD step;
(z, signed amplitude, scaled distance to the sheet). -/
def scaledStep (D : Data) (t : ℝ) (p : Phase) : Phase :=
  let z := p.1
  let x := p.2.1
  let u := p.2.2
  let y := (t*u,z)
  let v := (t*x,y)
  let db := fderiv ℝ D.B v
  let drift (d : (Plane → ℝ) → Plane → ℝ) (Bdir : ℝ) :=
    d D.h y + d D.s y*x^2/2 + t*(d D.φ y)*x^3 +
    t^2*(d D.ψ y)*x^4 + t^3*Bdir*x^5
  (z-t^2*drift pz (db (0,0,1)),
   (1-D.s y)*x-3*t*D.φ y*x^2-4*t^2*D.ψ y*x^3-
     5*t^3*D.B v*x^4-t^4*(db (1,0,0))*x^5,
   u-t*drift pr (db (0,1,0)))

def pairStep (D : Data) (t : ℝ) (p : Phase) := scaledStep D t (scaledStep D t p)

/-- Pointwise jet only, in particular with no uniform bound or GD orbit hypothesis. -/
def PairActionJet : Prop := ∀ D : Data, ∃ U : Phase → ℝ, ContDiffOn ℝ ∞ U (omega D) ∧
  ∀ p ∈ omega D, Action.Jet2 (fun t =>
    frozen D (pairStep D t p) + t*U (pairStep D t p) -
    (frozen D p + t*U p) - 2*t^2*kappa D p.1*frozen D p) 0 0 0

end EoS.R4

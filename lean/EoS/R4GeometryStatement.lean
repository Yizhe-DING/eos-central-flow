module

public import EoS.R4Statement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
noncomputable section
namespace EoS.R4
open Set
open scoped BigOperators ContDiff

def width (b d H l : ℝ) := 2*Real.sqrt (2*(H-R3.Action.V b d l))
def DiskMeanStatement : Prop := ∀ b d H lo hi : ℝ, 0<b → 0<d →
  R3.Action.V b d lo=H → R3.Action.V b d hi=H →
  (∫ l in lo..hi, Real.exp (2*l)*width b d H l) =
    (2*b/d)*(∫ l in lo..hi, width b d H l)

abbrev Frame (m : ℕ) := Option (Fin m) → ℝ
def partialD {m : ℕ} (f : Frame m → ℝ) (i : Option (Fin m)) (p : Frame m) :=
  fderiv ℝ f p (Pi.single i 1)
def lap {m : ℕ} (f : Frame m → ℝ) (p : Frame m) :=
  ∑ i, partialD (partialD f i) i p

/-- At the given point the orthonormal frame has normal coordinate none.
The trace is taken along the tangent orthonormal coordinates. -/
def TangentDivStatement : Prop := ∀ (m : ℕ) (s h w : Frame m → ℝ) (p : Frame m),
  ContDiff ℝ ∞ s → ContDiff ℝ ∞ h → DifferentiableAt ℝ w p →
  (∀ i : Fin m, partialD s (some i) p=0) →
  (∑ i : Fin m, partialD (fun y => -partialD h (some i) y - w y/2*partialD s (some i) y)
    (some i) p) =
    -(lap h p)-w p/2*lap s p+
    partialD (partialD h none) none p+w p/2*partialD (partialD s none) none p

def flip (a b x : ℝ) := -x+a*x^2+b*x^3
def FlipStatement : Prop := ∀ φ ψ : ℝ,
  ∃ R : ℝ → ℝ, Continuous R ∧ ∀ x : ℝ,
    flip (-3*φ) (-4*ψ) (flip (-3*φ) (-4*ψ) x) =
    x+(8*ψ-18*φ^2)*x^3+x^4*R x

end EoS.R4

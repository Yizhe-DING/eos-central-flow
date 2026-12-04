module

public import EoS.R3AreaDifferential
public import EoS.R3TaylorJets

@[expose] public section
noncomputable section
namespace EoS.R4.Action

open EoS.R3.Action

/-- Transverse energy drift of the second order even part of the flip map.
The normalized normal coordinate is r / sqrt ε. -/
def source (a lam h c : ℝ) (p : CircleState) : ℝ :=
  let q := Real.exp (2*p.2.1)
  let f := drive p.1 p.2.1
  let u := p.2.2
  (-f)*((lam-a^2)*u^2/2+c*q) - (h+lam*q/2)*u^2 + a^2*(q*u^2+f^2)/2

def rate (a lam h c b : ℝ) := (2*a^2-lam+4*c)*b-h

/-- The β-derivative of the frozen action is multiplied by w=dβ/dt.
This local identity is evaluated at every phase, including the oscillator centre. -/
def HomologicalStatement : Prop := ∀ a lam h φ ψ w : ℝ, a ≠ 0 →
    ∃ R : CircleState → ℝ, Taylor.Smooth R ∧ ∀ p ∈ positiveCylinder,
    a*fderiv ℝ R p (phaseField p) + w*Pphase p +
      Hphase p*source a lam h (4*ψ-9*φ^2) p =
      ((2*a^2-lam+16*ψ-36*φ^2)*p.1-h)*phaseArea p

/-- Original loss. The normal curvature, normal tilt Hessian, cubic and quartic
coefficients are independent real parameters. -/
def loss (lam h φ ψ ε x r : ℝ) : ℝ :=
  (2+r+lam*r^2/2)*x^2/2+φ*x^3+ψ*x^4+ε*(-r+h*r^2/2)

def gd (lam h φ ψ ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1-deriv (fun x => loss lam h φ ψ ε x p.2) p.1,
   p.2-deriv (fun r => loss lam h φ ψ ε p.1 r) p.2)

def orbit (lam h φ ψ ε x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x,0)
  | k+1 => gd lam h φ ψ ε (orbit lam h φ ψ ε x k)

def measure (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  envF 1 (Real.log (|p.1|/Real.sqrt ε)) (p.2/Real.sqrt ε)

/-- A bounded-seed, arbitrary fixed horizon assertion for genuine GD. -/
def PolynomialDriftStatement : Prop := ∀ lam h φ ψ T M η : ℝ,
  0 ≤ T → 0 ≤ M → 0 < η → ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x : ℝ,
    0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M → |x| = Real.sqrt ε * Real.exp (-E) →
    ∀ k : ℕ, (k:ℝ)*ε ≤ T →
    |measure ε (orbit lam h φ ψ ε x k) -
      Real.exp ((2*(1-lam/2+8*ψ-18*φ^2)-h)*((k:ℝ)*ε))*measure ε (x,0)| ≤ η

end EoS.R4.Action

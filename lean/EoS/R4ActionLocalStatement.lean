module

public import EoS.R4ActionStatement
@[expose] public section
noncomputable section
namespace EoS.R4.Action

open EoS.R3.Action

abbrev Phase := ℝ × ℝ

/-- Exact scaled gradient step, with C=3φ and D=4ψ. -/
def scaled (lam h C D t : ℝ) (p : Phase) : Phase :=
  let x := p.1
  let u := p.2
  (-x*(1+t*(u+C*x)+t^2*(lam/2*u^2+D*x^2)),
   u+t*(1-(1/2)*x^2)+t^2*(-(h+(lam/2)*x^2)*u))

def pair (lam h C D t : ℝ) (p : Phase) := scaled lam h C D t (scaled lam h C D t p)

def frame (p : Phase) : CircleState := (1,Real.log p.1,p.2)
def oscArea (p : Phase) := phaseArea (frame p)

def LocalStatement : Prop := ∀ lam h φ ψ : ℝ, ∃ corr : Phase → ℝ,
  ∀ K : ℝ, 1 ≤ K → ∃ L : ℝ, 1 ≤ L ∧ ∀ t : ℝ, 0 < t → t ≤ 1/L →
  ∀ p : Phase, p.1 ≠ 0 → |Real.log p.1| ≤ K → |p.2| ≤ K →
    let s := scaled lam h (3*φ) (4*ψ) t p
    let d := pair lam h (3*φ) (4*ψ) t p
    let κ := 2*(1-lam/2+8*ψ-18*φ^2)-h
    s.1 ≠ 0 ∧ d.1 ≠ 0 ∧ |corr p| ≤ L ∧ |corr d| ≤ L ∧
    |oscArea s - oscArea p| ≤ L*t ∧
    |(oscArea d+t*corr d)-Real.exp (2*κ*t^2)*(oscArea p+t*corr p)| ≤ L*t^3

end EoS.R4.Action

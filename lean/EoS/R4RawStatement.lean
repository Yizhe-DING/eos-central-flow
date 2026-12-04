module

public import EoS.R4Scaled

@[expose] public section
noncomputable section
namespace EoS.R4

open Action (Jet2)

def RawPairJets : Prop := ∀ (D : Data) (p : Phase), p.2.1 ≠ 0 →
    let z := p.1
    let x := p.2.1
    let u := p.2.2
    let a := slope D z
    let b := beta D z
    let f := b-x^2/2
    let lam := rr D.s z
    let h := rr D.h z
    let C := 3*D.φ (0,z)
    let D4 := 4*D.ψ (0,z)
    let P (t : ℝ) := pairStep D t p
    Jet2 (fun t => (P t).1) z 0 (4*speed D z) ∧
    HasDerivAt (fun t => (P t).2.1) (2*a*x*u) 0 ∧
    Jet2 (fun t => Real.log (P t).2.1) (Real.log x) (2*a*u)
      (2*(a^2*f+(lam-a^2)*u^2+2*(D4-C^2)*x^2-a*C*x*u)) ∧
    Jet2 (fun t => (P t).2.2) u (2*a*f)
      (2*(-(2*h+(lam+a^2)*x^2)*u-a*C*x^3))

end EoS.R4

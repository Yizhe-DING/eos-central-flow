module

public import EoS.R4RawStatement
public import EoS.R4ActionHomological

@[expose] public section
noncomputable section
namespace EoS.R4

open EoS.R3.Action Set
open scoped ContDiff

def MovingStatement : Prop := ∀ D : Data, ∃ U : Phase → ℝ,
  ContDiffOn ℝ ∞ U (omega D) ∧ ∀ p ∈ omega D,
    let z := p.1
    let x := p.2.1
    let u := p.2.2
    let a := slope D z
    let b := beta D z
    let f := b-x^2/2
    let q : CircleState := (b,Real.log x,u)
    let w := speed D z*deriv (beta D) z
    let lam := rr D.s z
    let h := rr D.h z
    let c := 4*D.ψ (0,z)-9*(D.φ (0,z))^2
    let C := 3*D.φ (0,z)
    HasDerivAt (fun t => U (pairStep D t p))
      (2*a*(Action.rate a lam h c b*phaseArea q-w*Pphase q-Hphase q*Action.source a lam h c q)
        -a^2*Hphase q*C*x*u*(f-x^2)) 0

end EoS.R4

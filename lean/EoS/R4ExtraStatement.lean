module

public import EoS.R4GeometryStatement
public import EoS.R3DoubleTrackingStatement

@[expose] public section
noncomputable section
namespace EoS.R4
open Set
open scoped ContDiff

def FreeJetsStatement : Prop := ∀ lam φ ψ h v : ℝ, ∃ D : Data,
  (∀ t, Flow D t (fun u => v*u)) ∧ D.φ (0,0)=φ ∧ D.ψ (0,0)=ψ ∧
  slope D 0=1 ∧ deriv (slope D) 0=1/2 ∧ rr D.s 0=lam ∧ rr D.h 0=h ∧
  normalH D 0= -1 ∧ speed D 0=v ∧
  kappa D 0=2*(1-lam/2+8*ψ-18*φ^2)-h+v/2

def BerthierCoefficientStatement : Prop := ∀ η ζ m : ℝ, 0<η →
  (2*(η^2-18*(η*ζ/2)^2)=η^2*(2-9*ζ^2)) ∧
  η^2*((2*m)/4+m/2+1/2-3*ζ/2+
    (-1/2+3*ζ/4+9*ζ^2/4)*2+(1-9*ζ^2)*(4+8*m)/8)=η^2*(2-9*ζ^2)*m

def LogJacobianCorrectionStatement : Prop :=
  deriv (deriv (fun y : ℝ => Real.log (1+y)-y)) 0 = -1

abbrev DoubleSeed := TwoModeData.Normal × TwoModeData.Sym
def TypicalGDStatement : Prop :=
  let S : Set DoubleSeed := {p | R3.DoubleTracking.cyclic p.1 p.2}
  IsOpen S ∧ Dense S ∧ ∀ p ∈ S, ∀ T : ℝ, 0 ≤ T →
    ∃ K : ℝ, 0 < K ∧ ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ ≤ η →
    (∀ k : ℕ, (k:ℝ)*δ^2 ≤ T → R3.DoubleTracking.size₁ (R3.DoubleTracking.orbit δ p.1 p.2 k) ≤ K*δ) ∧
    ∀ k N : ℕ, 0 < N → ((k:ℝ)+N)*δ^2 ≤ T → ∀ i j : Fin 2,
      |(∑ m ∈ Finset.range N, R3.DoubleTracking.component (R3.DoubleTracking.orbit δ p.1 p.2 (k+m)).1 i *
          R3.DoubleTracking.component (R3.DoubleTracking.orbit δ p.1 p.2 (k+m)).1 j)/((N:ℝ)*δ^2) -
        (if i=j then 2 else 0)| ≤ K*(δ + 1/((N:ℝ)*δ))

end EoS.R4

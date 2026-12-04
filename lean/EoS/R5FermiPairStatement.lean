module
public import EoS.R5FermiGaugeMap

/- R5-02 §6 requires the stable mode to have approached its slaved value.
Test two consecutive true updates starting at an allowed stable entrance. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiGauge.Model

def firstPair (t : ℝ) : ℝ :=
  let p := seed t (t^2)
  (remainder (t^2) p).1 1 + (remainder (t^2) (step (t^2) p)).1 1

def PairStatement : Prop :=
  (∀ t : ℝ, firstPair t = -t^3 + t^2*Real.cos (t^2-t^3)*Real.sin (t^2-t^3)) ∧
  (∀ t : ℝ, 0<t → t≤1/2 → t^3/2 ≤ |firstPair t|) ∧
  ∀ C r : ℝ, 0<C → 0<r → ∃ t : ℝ, 0<t ∧ t<r ∧
    Flat.Entry data 1 (t^2) 0 (center 0) (seed t (t^2)) ∧ C*t^4 < |firstPair t|

end EoS.R5.FermiGauge.Model

module

public import EoS.TwoModeGlobalFinite

@[expose] public section
noncomputable section
namespace EoS.TwoMode

def axisState (t : ℝ) : Global.State := ![Real.sqrt 2,0,0,0,2*t]

def transverseVariation (b v : ℝ → ℝ) : Prop := ∀ t,
  HasDerivAt b (Real.sqrt 2*v t+2*t*b t) t ∧ HasDerivAt v (-Real.sqrt 2*b t) t

def growingB (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, Real.exp (s^2)
def growingV (t : ℝ) : ℝ := (Real.exp (t^2)-2*t*growingB t)/Real.sqrt 2

/-- Two rows of the original Jacobian along the escaping axis form a closed
subsystem. Its growing mode is distinct from a rigid rotation of the axis. -/
def AxisVariationStatement : Prop :=
  (∀ (t : ℝ) (e : Global.State),
    HasDerivAt (fun r : ℝ => Global.field (fun i => axisState t i+r*e i) 1)
      (Real.sqrt 2*e 3 + 2*t*e 1) 0 ∧
    HasDerivAt (fun r : ℝ => Global.field (fun i => axisState t i+r*e i) 3)
      (-Real.sqrt 2*e 1) 0) ∧
  (∀ b v : ℝ → ℝ, transverseVariation b v → ∀ t,
    deriv b t = deriv b 0 * Real.exp (t^2) ∧
    b t = b 0 + deriv b 0 * growingB t) ∧
  transverseVariation growingB growingV ∧ deriv growingB 0 = 1

end EoS.TwoMode

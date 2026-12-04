module
public import EoS.R5FlatStatement

/- R5-03 §5. Keep the frozen parabolic cylinder and its ambient potential,
and add a squared sharpness penalty to the tilt. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ParabolicTilt
open Flat Flat.Witness

def tilt (z : Vec 3) : ℝ :=
  curvedH z + (factor (z 1)*(1+(z 0)^2)-2)^2/2
def sigma (y : Vec 2) : ℝ :=
  let a := inducedGrad curvedS y
  (-2)*inducedInner y a (inducedGrad (tilt ∘ embed) y) / inducedInner y a a
def field (y : Vec 2) :=
  -inducedGrad (tilt ∘ embed) y - (sigma y/2) • inducedGrad curvedS y
def slope (u : ℝ) :=
  let y := vec2 u 0
  Real.sqrt (inducedInner y (inducedGrad curvedS y) (inducedGrad curvedS y))
def arclength (u : ℝ) := ∫ z in (0:ℝ)..u, Real.sqrt (1+z^2)

/-- At the origin the unit sharpness gradient is the straight v coordinate
line and the center velocity is the u coordinate unit. The fiber normal is e₃.
The v line is an ambient straight line on the cylinder and hence a geodesic. -/
def rate :=
  let s := fun v : ℝ => curvedS (vec2 0 v)
  let h := fun v : ℝ => tilt (embed (vec2 0 v))
  let g := fun x : ℝ => curvedG (vec3 0 0 x)
  sigma 0 * ((slope 0)^2 - (deriv^[2] s) 0/2 +
    8*((deriv^[4] g) 0/24) - 18*((deriv^[3] g) 0/6)^2) -
    (deriv^[2] h) 0 + deriv (fun u => Real.log (slope u)) 0

def WitnessStatement : Prop :=
  (∀ u : ℝ, HasDerivAt arclength (Real.sqrt (1+u^2)) u ∧
    ∀ a b : ℝ, ((deriv arclength u)*a)^2+b^2=(1+u^2)*a^2+b^2) ∧
  (∀ v : ℝ, embed (vec2 0 v) = vec3 0 v 0) ∧
  inducedGrad curvedS 0 = vec2 0 1 ∧ field 0 = vec2 1 0 ∧ sigma 0=2 ∧ rate= -1 ∧
  ∃ (T : ℝ) (Y : ℝ → Vec 2), 0<T ∧ Y 0=0 ∧ ∀ t ∈ Set.Icc 0 T,
    curvedS (Y t)=2 ∧ 0<sigma (Y t) ∧ HasDerivWithinAt Y (field (Y t)) (Set.Icc 0 T) t

end EoS.R5.ParabolicTilt

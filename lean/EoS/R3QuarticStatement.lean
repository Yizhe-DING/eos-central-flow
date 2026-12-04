module

public import EoS.R3ConfinementStatement

@[expose] public section
noncomputable section
namespace EoS.R3.Action

/-- A constant quartic perturbation of the original sliding loss, with
unchanged sharpness, cubic coefficient, tilt, and active central flow. -/
def quarticLoss (ψ ε x r z : ℝ) := EoS.Sliding.loss ε x r z + ψ*x^4
def quarticGD (ψ ε : ℝ) (p : EoS.Sliding.Point) : EoS.Sliding.Point :=
  ⟨p.x-deriv (fun x => quarticLoss ψ ε x p.r p.z) p.x,
   p.r-deriv (fun r => quarticLoss ψ ε p.x r p.z) p.r,
   p.z-deriv (fun z => quarticLoss ψ ε p.x p.r z) p.z⟩
def quarticOrbit (ψ ε x : ℝ) : ℕ → EoS.Sliding.Point
  | 0 => ⟨x,0,0⟩
  | k+1 => quarticGD ψ ε (quarticOrbit ψ ε x k)
def quarticArea (ε : ℝ) (p : EoS.Sliding.Point) :=
  envF (1+p.z) (Real.log (|p.x|/Real.sqrt ε)) (p.r/Real.sqrt ε)
def quarticFastL (ψ t l u : ℝ) :=
  l+Real.log (1+t*u+(t*u)^2+4*ψ*t^2*Real.exp (2*l))
def quarticGain (ψ s : ℝ) := Real.exp (16*ψ*(s+s^2/2))

def QuarticLocalStatement : Prop := ∀ ψ : ℝ, 0 ≤ ψ →
  ∃ correction : ℝ → ℝ → ℝ → ℝ, ∀ B : ℝ, 1 ≤ B → ∃ L : ℝ, 1 ≤ L ∧
  ∀ b l u : ℝ, 1/2 ≤ b → |b| ≤ B → |l| ≤ B → |u| ≤ B →
    |correction b l u| ≤ L ∧ |envF b l u| ≤ L ∧ ∀ t : ℝ, 0 < t → t ≤ 1/L →
      let b' := b+t^2*(1+t*u)
      let l' := quarticFastL ψ t l u
      let u' := fastP 0 b t l u
      |(envF b' l' u' + t*correction b' l' u') -
        Real.exp (16*ψ*b*t^2)*(envF b l u+t*correction b l u)| ≤ L*t^3

def QuarticDriftStatement : Prop := ∀ ψ : ℝ, 0 ≤ ψ → ∀ T M η : ℝ,
  0 ≤ T → 0 ≤ M → 0 < η → ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x : ℝ,
    0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M → |x| = Real.sqrt ε * Real.exp (-E) →
    ∀ k : ℕ, (k:ℝ)*ε ≤ T →
    |quarticArea ε (quarticOrbit ψ ε x k) -
      quarticGain ψ ((k:ℝ)*ε)*quarticArea ε (quarticOrbit ψ ε x 0)| ≤ η

end EoS.R3.Action

module

public import EoS.R3ActionStatement

@[expose] public section
noncomputable section
namespace EoS.R3.Action

def envF (b l u : ℝ) := area b 1 (u^2/2 + V b 1 l)
def drive (b l : ℝ) := b-Real.exp (2*l)/2
def K (b l u : ℝ) := u^3/6-u*drive b l/2
def flowK (b l u : ℝ) := ((Real.exp (2*l)+drive b l)*u^2-(drive b l)^2)/2

/-- A local calculus question for the fixed, one-dimensional potential.
Here h is its energy derivative, P is its parameter derivative at fixed
state, C is a periodic primitive of -P along the fast Hamilton field.
All five increments (a,w,j,v,t) are independent test numbers. No discrete
orbit, loss A, learning rate, or time horizon occurs in this condition. -/
def UniversalCorrector : Prop :=
  ∃ h P C : ℝ → ℝ → ℝ → ℝ, ∀ B : ℝ, 1 ≤ B → ∃ L : ℝ, 1 ≤ L ∧
  ∀ b l u a w j v t : ℝ,
  1/2 ≤ b → |b| ≤ B → |l| ≤ B → |u| ≤ B →
  |a| ≤ B → |w| ≤ B → |j| ≤ B → |v| ≤ B → 0 < t → t ≤ 1/L →
  let f := drive b l
  let q := Real.exp (2*l)
  let b' := b+t^2*w
  let l' := l+t*a*u+t^2*j
  let u' := u+t*a*f+t^2*v
  |P b l u| ≤ L ∧ |h b l u| ≤ L ∧ |C b l u| ≤ L ∧ |h b l u*K b l u| ≤ L ∧
  |envF b' l' u' - envF b l u -
    t^2*(w*P b l u+h b l u*(-f*j+u*v+a^2*(q*u^2+f^2)/2))| ≤ L*t^3 ∧
  |C b' l' u' - C b l u + t*a*P b l u| ≤ L*t^2 ∧
  |h b' l' u'*K b' l' u' - h b l u*K b l u -
    t*a*h b l u*flowK b l u| ≤ L*t^2

def AveragingImplicationStatement : Prop := UniversalCorrector → AdiabaticStatement

end EoS.R3.Action

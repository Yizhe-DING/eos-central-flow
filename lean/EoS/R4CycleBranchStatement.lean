module

public import EoS.R4Statement

@[expose] public section
noncomputable section
namespace EoS.R4
open Filter Topology

/-- A branch parametrized by signed square root of the step parameter. -/
def CycleBranchStatement : Prop := ∀ D : Data, OneDim D → normalH D 0<0 →
  ∃ a r : ℝ → ℝ, ContinuousAt a 0 ∧ ContinuousAt r 0 ∧
  a 0=Real.sqrt (-2*normalH D 0/slope D 0) ∧ r 0=0 ∧
  ∀ᶠ t in 𝓝 (0:ℝ), t≠0 →
    let p : Plane := (t*a t,r t)
    let T := planar D (t^2)
    T p≠p ∧ T (T p)=p

def CycleLinearStatement : Prop := ∀ D : Data, OneDim D → normalH D 0<0 →
  ∃ μ : ℝ, 0<μ ∧ ∀ ε : ℝ, 0<ε → ε≤μ →
    let T := planar D ε
    ∃ p : Plane, T p≠p ∧ T (T p)=p ∧
      let J := fderiv ℝ (T ∘ T) p
      let a := (J (1,0)).1
      let b := (J (0,1)).1
      let c := (J (1,0)).2
      let d := (J (0,1)).2
      (a+d)^2 < 4*(a*d-b*c) ∧ (kappa D 0<0 → a*d-b*c<1) ∧
        (0<kappa D 0 → 1<a*d-b*c)

end EoS.R4

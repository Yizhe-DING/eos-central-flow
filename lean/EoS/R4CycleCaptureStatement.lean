module

public import EoS.R4CycleBranch

@[expose] public section
noncomputable section
namespace EoS.R4.Branch
open Filter Topology

/-- A radius in scaled phase coordinates, common to every sufficiently fine grid.
The point supplied here is shared by the linear test and both phase signs. -/
def CaptureStatement : Prop := ∀ D : Data, OneDim D → normalH D 0<0 → kappa D 0<0 →
  ∃ ρ μ : ℝ, 0<ρ ∧ 0<μ ∧ ∀ ε : ℝ, 0<ε → ε≤μ →
  let T := planar D ε
  ∃ p : Plane, T p≠p ∧ T (T p)=p ∧
    (let J := fderiv ℝ (T ∘ T) p
     let a := (J (1,0)).1
     let b := (J (0,1)).1
     let c := (J (1,0)).2
     let d := (J (0,1)).2
     (a+d)^2<4*(a*d-b*c) ∧ a*d-b*c<1) ∧
    ∀ x r : ℝ, |(|x|/Real.sqrt ε)-root D| + |r/Real.sqrt ε| ≤ ρ →
      Tendsto (fun k : ℕ => min (dist (T^[k] (x,r)) p) (dist (T^[k] (x,r)) (T p))) atTop (𝓝 0)

end EoS.R4.Branch

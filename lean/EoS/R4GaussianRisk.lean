module

public import EoS.R4GaussianStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Exit starting at a general physical point and a general reference time index. -/
def shiftedExit (D : Data) (δ ν : ℝ) (Y : ℝ → ℝ) (E η : ℝ)
    (i n : ℕ) (p : Point) : Set Stream :=
  {w | ∃ j≤n, (fun q : Point => q.x=0 ∨ η≤deviation D (δ^2) Y E (((i+j:ℕ):ℝ)*δ^2) q)
    (raw D (δ^2) ν j p w)}

def risk (D : Data) (δ ν : ℝ) (Y : ℝ → ℝ) (E η : ℝ) (i n : ℕ) (p : Point) :=
  law n (shiftedExit D δ ν Y E η i n p)

end EoS.R4.Gauss

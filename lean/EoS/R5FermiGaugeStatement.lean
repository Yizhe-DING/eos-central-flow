module
public import EoS.R5FlatStatement

/- R5-03 §§2–3. Test the tangent component on two bounded-depth entrances
   in the rotating normal eigenframe of an intrinsically flat plane. -/
@[expose] public section
noncomputable section
namespace EoS.R5.GaugeTest

/-- Restrict the ambient loss to variation of the second base coordinate.
The first base coordinate is fixed at u=0, where the normal eigenvalues are
2 and 1. The ambient Cartesian normal coordinates stay fixed in this partial. -/
def slice (ε X W y : ℝ) : ℝ :=
  (Real.cos y * X + Real.sin y * W)^2 +
    (-Real.sin y * X + Real.cos y * W)^2/2 - ε*y

/-- Physical y update minus coordinate gradient update. In the prescribed
Fermi frame the pulled-back tilt is -u/2-y and the spectrum depends only on u. -/
def discrepancy (t w : ℝ) : ℝ := -deriv (slice (t^2) t w) 0 - t^2

/-- Necessary scalar trace of the full-tube bound. For the smooth coefficient
we test its size only on the stable axis at ε=0. For the remainder we test
only the two admissible first steps ε=t², x=t, w=±t² (B=1 and E=0). -/
def EntranceFactor (D : ℝ → ℝ → ℝ) : Prop :=
  ∃ (R : ℝ × ℝ × ℝ → ℝ) (C r : ℝ), 0 < C ∧ 0 < r ∧ ContDiffAt ℝ 1 R 0 ∧
    (∀ w : ℝ, |w| < r → |R (0,0,w)| ≤ C*w^2) ∧
    ∀ t : ℝ, 0 < t → t < r → ∀ w : ℝ, w = t^2 ∨ w = -t^2 →
      |D t w - t*R (t^2,t,w)| ≤ C*(t^2+t^2+w^2)^2

def GaugeObstructionStatement : Prop :=
  (∀ t w : ℝ, discrepancy t w = -t*w) ∧ ¬ EntranceFactor discrepancy

end EoS.R5.GaugeTest

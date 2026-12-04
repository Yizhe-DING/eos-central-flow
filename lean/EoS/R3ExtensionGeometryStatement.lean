module

public import EoS.R3ExtensionStatement

@[expose] public section
noncomputable section
namespace EoS.R3.Extension

/-- The tube condition on the raw loss determines the transverse jets and
    the strictly complementary critical sheet for every admissible datum. -/
def ExtensionGeometryStatement : Prop := ∀ A, Good A → ∀ D : Data A,
  (∀ r z : ℝ, |r| < D.radius → D.s r z = sharp A r z ∧ D.φ r z = 0 ∧
    ∀ x : ℝ, |x| < D.radius → D.ψ x r z = x*D.b x) ∧
  (∀ r z : ℝ, |r| < min D.radius (1/8) → 0 < deriv (fun v => D.s v z) r) ∧
  (∀ z : ℝ, 0 ≤ z →
    let sr := deriv (fun v => D.s v z) 0
    let sz := deriv (D.s 0) z
    let hr := deriv (fun v => D.h v z) 0
    let hz := deriv (D.h 0) z
    D.s 0 z = 2 ∧ sr*hr+sz*hz < 0 ∧ sr^2+sz^2 = (A z)^2 ∧
      hr+sr*(2*(1+z))/2 = 0 ∧ -(hz+sz*(2*(1+z))/2) = 1)

end EoS.R3.Extension

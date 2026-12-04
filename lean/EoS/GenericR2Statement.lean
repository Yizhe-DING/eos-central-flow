module

public import EoS.Statements

@[expose] public section
noncomputable section
namespace EoS.TwoMode

abbrev Initial := ℝ × ℝ × ℝ × ℝ × ℝ

def angular (a b u v w : ℝ) : ℝ := a*(v*a+w*b)-b*(u*a+v*b)
def sizeSq (a b u v w : ℝ) : ℝ := a^2+b^2+u^2+2*v^2+w^2
def invariant (a b u v w : ℝ) : ℝ :=
  angular a b u v w * Real.exp (-(sizeSq a b u v w)/4)

def generic : Set Initial :=
  {p | p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ angular p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ≠ 0}

def GenericDataStatement : Prop := IsOpen generic ∧
  ∀ p : Initial, p.1 ≠ 0 → p.2.1 ≠ 0 → p ∈ closure generic

/-- Boundedness and quantitative componentwise Cesàro error for any solution
with nonzero oriented area at its initial time. -/
def GenericOrbitStatement : Prop :=
  ∀ a b u v w : ℝ → ℝ, Solves a b u v w →
    angular (a 0) (b 0) (u 0) (v 0) (w 0) ≠ 0 →
    (∀ t : ℝ, invariant (a t) (b t) (u t) (v t) (w t) =
       invariant (a 0) (b 0) (u 0) (v 0) (w 0)) ∧
    ∃ B : ℝ, 0 < B ∧
      (∀ t : ℝ, sizeSq (a t) (b t) (u t) (v t) (w t) ≤ B) ∧
      ∀ T : ℝ, 0 < T →
        |(∫ t in (0:ℝ)..T, (a t)^2)/T-2| ≤ 2*Real.sqrt B/T ∧
        |(∫ t in (0:ℝ)..T, a t*b t)/T| ≤ 2*Real.sqrt B/T ∧
        |(∫ t in (0:ℝ)..T, (b t)^2)/T-2| ≤ 2*Real.sqrt B/T

end EoS.TwoMode

module

public import EoS.R4TransportStatement
public import EoS.NoiseR3GaussianStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

abbrev Stream := ℕ → ℝ

def kick (p : Point) (v : ℝ) : Point := ⟨p.x+v,p.r,p.z⟩

/-- Prepend an independent innovation; unused indices of a finite sample are zero. -/
def prepend (w : ℝ × Stream) : Stream
  | 0 => w.1
  | i+1 => w.2 i

def law : ℕ → Measure Stream
  | 0 => Measure.dirac (fun _ => 0)
  | k+1 => ((gaussianReal 0 1).prod (law k)).map prepend

/-- Consume the first j entries as transverse innovations in the true gradient map. -/
def raw (D : Data) (ε ν : ℝ) : ℕ → Point → Stream → Point
  | 0,p,_ => p
  | j+1,p,w => raw D ε ν j (kick (gd D ε p) (ν*w 0)) (fun i => w (i+1))

def deviation (D : Data) (ε : ℝ) (Y : ℝ → ℝ) (E t : ℝ) (p : Point) :=
  |p.r|+‖obs D ε p-refPath D Y E t‖

def jointExit (D : Data) (ε ν : ℝ) (Y : ℝ → ℝ) (E x η : ℝ) (k : ℕ) : Set Stream :=
  {w | ∃ j≤k, (fun p : Point => p.x=0 ∨ η≤deviation D ε Y E ((j:ℝ)*ε) p)
    (raw D ε ν j ⟨x,0,Y 0⟩ w)}

def GaussianWeakLaw : Prop := ∀ (D : Data) T Y, 0≤T → Flow D T Y →
  ∀ M η : ℝ, 0≤M → 0<η → ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ ε ν E x : ℝ,
  0<ε → ε≤μ → 0≤ν → ν≤ε → 0≤E → E≤M → |x|=Real.sqrt ε*Real.exp (-E) →
  ∀ k : ℕ, (k:ℝ)*ε≤T → law k (jointExit D ε ν Y E x η k) ≤
    ENNReal.ofReal (C*(Real.sqrt ε+(ν/ε)^2))

/-- Uniform deterministic drift and second-order transverse kick bound on the same tube. -/
def CompactGaussianJet : Prop := ∀ (D : Data) T Y, 0≤T → Flow D T Y →
  ∀ M : ℝ, 0≤M → ∃ L ρ a : ℝ, 1≤L ∧ 0<ρ ∧ 0<a ∧ ∃ J : ℝ → Point → ℝ,
  ∀ δ E t : ℝ, 0<δ → δ≤1/L → 0≤E → E≤M → 0≤t → t+δ^2≤T →
  ∀ p : Point, p.x≠0 → deviation D (δ^2) Y E t p≤ρ →
  let q := gd D (δ^2) p
  let P : Plane := (p.z,J δ p)
  let Q : Plane := (q.z,J δ q)
  let W := refPath D Y E t
  let V := refPath D Y E (t+δ^2)
  ‖obs D (δ^2) p-P‖+|p.r|≤L*δ ∧
  ‖Q-P-δ^2 • rhs D P‖≤L*δ^3 ∧ ‖V-W-δ^2 • rhs D W‖≤L*δ^3 ∧
  ‖rhs D P-rhs D W‖≤L*‖P-W‖ ∧
  ∀ v : ℝ, |v|≤a →
    let b := kick q (δ*v)
    let c := kick q (δ*(-v))
    b.x≠0 ∧ ‖obs D (δ^2) b-(b.z,J δ b)‖+|b.r|≤L*δ ∧
    |J δ b-J δ q|≤L*|v| ∧ |(J δ b-J δ q)+(J δ c-J δ q)|≤L*v^2

end EoS.R4.Gauss

module

public import EoS.R4GaussianPaths
public import EoS.R4GaussianSquareStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

def err (D : Data) (Y : ℝ → ℝ) (J : ℝ → Point → ℝ) (δ E : ℝ) (i : ℕ) (p : Point) : Plane :=
  (p.z,J δ p) - refPath D Y E ((i:ℝ)*δ^2)

def score (D : Data) (Y : ℝ → ℝ) (J : ℝ → Point → ℝ) (δ E θ r : ℝ) (i : ℕ) (p : Point) :=
  open Classical in
  if bad D δ Y E θ i p then 1 else min 1 (Gaussian.square (err D Y J δ E i p)/r^2)

def JetAt (D : Data) (Y : ℝ → ℝ) (J : ℝ → Point → ℝ) (δ E L a : ℝ) (i : ℕ) (p : Point) : Prop :=
  let t := (i:ℝ)*δ^2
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

def ScoreTransition : Prop := ∀ L r a : ℝ, 1≤L → 0<r → r≤1 → 0<a →
  ∃ H : ℝ, 1≤H ∧ ∀ (D : Data) (Y : ℝ → ℝ) (J : ℝ → Point → ℝ) (δ τ E θ : ℝ) (i : ℕ) (p : Point),
   0<δ → δ≤1 → L*δ+r≤θ → JetAt D Y J δ E L a i p → score D Y J δ E θ r i p<1 →
    let f (g : ℝ) := score D Y J δ E θ r (i+1) (kick (gd D (δ^2) p) ((δ*τ)*g))
    (∫⁻ g, (ENNReal.ofReal (f g)+ENNReal.ofReal (f (-g)))/2 ∂gaussianReal 0 1) ≤
      ENNReal.ofReal ((1+H*δ^2)*score D Y J δ E θ r i p+H*(δ^3+τ^2))

end EoS.R4.Gauss

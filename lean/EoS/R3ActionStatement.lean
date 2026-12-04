module

public import EoS.R3Data

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open Filter
open scoped Topology

def W (v : ℝ) := Real.exp (2*v)/2-v
def V (b d ℓ : ℝ) := -b*ℓ + d*Real.exp (2*ℓ)/4
def center (b d : ℝ) := Real.log (2*b/d)/2
def radius (e : ℝ) := 2*(|e|+2)
def J (e : ℝ) :=
  (∫ v in -(radius e)..(radius e), Real.sqrt (2*(e-W v)))/Real.pi

/-- b = |c|, d = |∇s|². H is the energy in the untranslated potential. -/
def area (b d H : ℝ) :=
  let a := center b d
  let R := radius (H/b+a)
  (∫ ℓ in (a-R)..(a+R), Real.sqrt (2*(H-V b d ℓ)))/Real.pi

def ScalingStatement : Prop := ∀ b d : ℝ, 0 < b → 0 < d →
  (∀ v, V b d (v+center b d) = b*(W v-center b d)) ∧
  (∀ e v, radius e ≤ |v| → Real.sqrt (2*(e-W v)) = 0) ∧
  ∀ H, area b d H = Real.sqrt b * J (H/b+center b d)

def fastL (δ ℓ p : ℝ) := ℓ + Real.log (1+δ*p+(δ*p)^2)
def fastP (m b δ ℓ p : ℝ) :=
  p + δ*(b-Real.exp (2*ℓ)/2) + δ^2*p*(2*m-Real.exp (2*ℓ))

def fastDet (m b δ ℓ p : ℝ) :=
  deriv (fun v => fastL δ v p) ℓ * deriv (fun w => fastP m b δ ℓ w) p -
  deriv (fun w => fastL δ ℓ w) p * deriv (fun v => fastP m b δ v p) ℓ

/-- Genuine original GD, expressed in scaled log-amplitude and normal coordinates.
The tangent coordinate at the input is held fixed in this partial Jacobian. -/
def OriginalStepStatement : Prop := ∀ δ ℓ p z : ℝ, 0 < δ →
  let x := δ*Real.exp ℓ
  let s := EoS.Sliding.step (δ^2) ⟨x,δ*p,z⟩
  let c := EoS.Confinement.step (δ^2) (x,δ*p)
  (Real.log (|s.x|/δ), s.r/δ) = (fastL δ ℓ p, fastP 0 (1+z) δ ℓ p) ∧
  (Real.log (|c.1|/δ), c.2/δ) = (fastL δ ℓ p, fastP 1 1 δ ℓ p)

def JacobianStatement : Prop := ∀ m b ℓ p : ℝ,
  (∀ δ, fastDet m b δ ℓ p = 1+δ^2*(2*m +
    3*δ*p*(1+δ*p)*Real.exp (2*ℓ)/(1+δ*p+(δ*p)^2))) ∧
  Tendsto (fun δ => (fastDet m b δ ℓ p-1)/δ^2) (𝓝[≠] 0) (𝓝 (2*m))

/-- The area diagnostic on the R3 family uses the leading oscillator at (0,z). -/
def stateArea (A : ℝ → ℝ) (ε : ℝ) (s : EoS.Sliding.Point) :=
  let d := (A s.z)^2
  let b := d*(1+s.z)
  let p := A s.z*s.r/Real.sqrt ε
  let ℓ := Real.log (|s.x|/Real.sqrt ε)
  area b d (p^2/2 + V b d ℓ)

/-- A3 target, compact normalized initial amplitudes, fixed slow horizon.
The candidate solution is I(t)=I(0) A(t)/A(0), including A=1. -/
def AdiabaticStatement : Prop := ∀ A, Good A → ∀ T M η : ℝ,
  0 ≤ T → 0 ≤ M → 0 < η → ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x₀ : ℝ,
    0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M → |x₀| = Real.sqrt ε * Real.exp (-E) →
      ∀ k : ℕ, (k:ℝ)*ε ≤ T →
        |stateArea A ε (orbit A ε x₀ k) -
          stateArea A ε (orbit A ε x₀ 0) * A ((k:ℝ)*ε)/A 0| ≤ η

end EoS.R3.Action

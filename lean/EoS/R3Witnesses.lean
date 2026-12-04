module

public import EoS.R3ExtensionAction
public import EoS.R3DynamicsStatement
public import EoS.NoiseR3

@[expose] public section
noncomputable section
namespace EoS.R3.Action

theorem slow_equations : SlowEquationsStatement := by
  intro A hA I ψ t
  have ha := (hA.1.differentiable (by norm_num)).differentiableAt (x:=t) |>.hasDerivAt
  have ha' : A t ≠ 0 := by have := (hA.2 t).1; linarith
  constructor
  · convert ((ha.const_mul I).div_const (A 0)) using 1
    field_simp
  constructor
  · convert (((hasDerivAt_id t).const_mul 2).exp.const_mul I) using 1 <;> simp only [id_eq]; ring
  · dsimp [quarticGain]
    convert ((((hasDerivAt_id t).add (((hasDerivAt_id t).pow 2).div_const 2)).const_mul (16*ψ)).exp.const_mul I) using 1 <;> simp only [id_eq, Pi.add_apply, Pi.pow_apply]; ring

end EoS.R3.Action

namespace EoS.R3

/-- Both estimates hold for the same nonzero step size, tolerance, seed, and
    genuinely variable slope and sixth-order loss. The interval includes a
    positive grid time. -/
theorem joint_example :
    let A := fun z : ℝ => 1+Real.sin z/4
    let D := Extension.exampleData A variable_slope
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ k : ℕ, (k:ℝ)*ε ≤ 1 →
      let p := Extension.rawOrbit D ε (Real.sqrt ε) k
      let start := Extension.rawOrbit D ε (Real.sqrt ε) 0
      |p.r|+|p.z-(k:ℝ)*ε| ≤ trackingConstant 1 * Real.sqrt ε ∧
      |Action.stateArea A ε p-Action.stateArea A ε start*A ((k:ℝ)*ε)/A 0| ≤ 1/100 := by
  dsimp only
  let A := fun z : ℝ => 1+Real.sin z/4
  let D := Extension.exampleData A variable_slope
  obtain ⟨μ,hm,pos⟩ := Extension.extension_tracking A variable_slope D 1 (by norm_num)
  obtain ⟨ν,hn,act⟩ := Extension.extension_adiabatic A variable_slope D 1 0 (1/100)
    (by norm_num) (by norm_num) (by norm_num)
  let ε := min 1 (min μ ν)
  have he : 0 < ε := lt_min (by norm_num) (lt_min hm hn)
  have em : ε ≤ μ := (min_le_right _ _).trans (min_le_left _ _)
  have en : ε ≤ ν := (min_le_right _ _).trans (min_le_right _ _)
  have hx : |Real.sqrt ε|=Real.sqrt ε*Real.exp (-(0:ℝ)) := by simp
  refine ⟨ε,he,min_le_left _ _,?_⟩
  intro k hk
  exact ⟨by simpa using pos ε 0 _ he le_rfl hx (by simpa using em) k hk,
    act ε 0 _ he en le_rfl le_rfl hx k hk⟩

theorem bounded_noise_example : ∀ k : ℕ,
    let ε : ℝ := 1/1048576
    let y := (NoiseR3.path ε (16*Real.sqrt ε) (fun _ => 1) k).y;
    -(1/2) ≤ y ∧ y ≤ -(1/4)+ε ∧
    (1/4 ≤ (k:ℝ)*ε → 1/8 ≤ |y-Delay.projectedY ((k:ℝ)*ε)|) := by
  exact NoiseR3.trapping _ (by norm_num) le_rfl (fun _ => 1) (by intro k; norm_num)

end EoS.R3

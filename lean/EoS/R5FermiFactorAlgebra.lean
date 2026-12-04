module
public import EoS.R5FermiInverseTaylor
public import EoS.R5FermiBaseBalance
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! R5-04. Extract the smooth coefficient vectors from the exact inverse
linearization. The stable input and the post-flip defect can be arbitrary
normal vectors, including critical components. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Set Filter
open scoped ContDiff Topology
variable {m q d : ℕ}

def baseCoeff (D : Data m q d) (y u : Vec m) (v w W : Vec (q+1)) (F : Vec d) (t x α β : ℝ) :=
  let B := frameD D y
  let J := fderiv ℝ D.gamma y
  (D.metric.gram y).symm (-J.adjoint ((B u) (β • v+t • W)) +
    α • (B.flip w).adjoint (D.frame y v) + x • (B.flip v).adjoint F + t • (B.flip w).adjoint F)

def normalCoeff (D : Data m q d) (y u : Vec m) (v W : Vec (q+1)) (t β : ℝ) :=
  -(D.frame y).toContinuousLinearMap.adjoint ((frameD D y u) (β • v+t • W))

def criticalCoeff (D : Data m q d) (y u : Vec m) (v W : Vec (q+1)) :=
  -inner ℝ ((frameD D y u) W) (D.frame y v)

private theorem post_factor (v W : Vec (q+1)) (t β : ℝ) :
    (t*β) • v + t^2 • W = t • (β • v+t • W) := by
  rw [smul_add,smul_smul,smul_smul,pow_two]

/-- At fixed radius subtract the entire reference base gradient. The
quotient by t³ is explicit and involves no division by t. -/
theorem base_coefficient_eq (D : Data m q d) {p : Pt m q} (hp : p∈D.chart.source)
    (ε : ℝ) (hz : (p.1,post D ε p)∈D.chart.source)
    (v w W : Vec (q+1)) (F T : Vec d) (t x α β : ℝ)
    (ξ : p.2 = (t*x) • v + t^2 • w)
    (postEq : post D ε p = (t*β) • v+t^2 • W)
    (ambientEq : ambientForce D ε p = (t*α) • D.frame p.1 v+t^2 • F)
    (tangentEq : impulse D ε p = t^2 • T) :
    let a := fderiv ℝ D.chart.symm (D.chart (p.1,post D ε p)) T
    t^2 • a.1 + baseGrad D ε p = t^3 • baseCoeff D p.1 a.1 v w W F t x α β := by
  let a := fderiv ℝ D.chart.symm (D.chart (p.1,post D ε p)) T
  have hy : p.1∈D.flat.openSet := (D.source_eq ▸ hp).1
  let G := D.metric.gram p.1
  apply G.injective
  apply ext_inner_right ℝ
  intro u
  have h := base_balance D hp ε hz u
  rw [tangentEq,map_smul] at h
  change Robust.pairing D.metric p.1 (t^2 • a.1) u +
    inner ℝ (Flat.grad (fun y => Flat.loss D.flat ε (y,p.2)) p.1) u =
    -inner ℝ ((frameD D p.1 (t^2 • a.1)) (post D ε p)) (fderiv ℝ D.gamma p.1 u) +
    inner ℝ (ambientForce D ε p) ((frameD D p.1 u) p.2) at h
  rw [postEq,post_factor,ambientEq] at h
  have co := connection_split D hy u v w F t α x
  rw [← ξ] at co
  rw [co] at h
  unfold Robust.pairing at h
  rw [D.metric.symm p.1 hy,map_smul] at h
  simp only [map_smul,smul_apply,real_inner_smul_left] at h
  change inner ℝ (G (t^2 • a.1+baseGrad D ε p)) u = inner ℝ (G (t^3 • baseCoeff D p.1 a.1 v w W F t x α β)) u
  unfold baseCoeff
  change inner ℝ (G (t^2 • a.1+G.symm (Flat.grad (fun y => Flat.loss D.flat ε (y,p.2)) p.1))) u =
    inner ℝ (G (t^3 • G.symm _)) u
  rw [map_add,map_smul,G.apply_symm_apply,map_smul,G.apply_symm_apply,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  simp only [inner_add_left,inner_neg_left,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left]
  change _ = t^3 * (-inner ℝ ((frameD D p.1 a.1) (β • v+t • W)) (fderiv ℝ D.gamma p.1 u) +
    α * inner ℝ (D.frame p.1 v) ((frameD D p.1 u) w) + x * inner ℝ F ((frameD D p.1 u) v) +
      t * inner ℝ F ((frameD D p.1 u) w))
  dsimp only [G]
  linarith only [h]

theorem normal_coefficients_eq (D : Data m q d) {p : Pt m q} (hp : p∈D.chart.source)
    (ε : ℝ) (hz : (p.1,post D ε p)∈D.chart.source)
    (v W : Vec (q+1)) (T : Vec d) (t β : ℝ)
    (postEq : post D ε p = (t*β) • v+t^2 • W) (tangentEq : impulse D ε p=t^2 • T) :
    let a := fderiv ℝ D.chart.symm (D.chart (p.1,post D ε p)) T
    t^2 • a.2 = t^3 • normalCoeff D p.1 a.1 v W t β ∧
    inner ℝ v (t^2 • a.2) = t^4*criticalCoeff D p.1 a.1 v W := by
  let a := fderiv ℝ D.chart.symm (D.chart (p.1,post D ε p)) T
  have hy : p.1∈D.flat.openSet := (D.source_eq ▸ hp).1
  have pair (u : Vec (q+1)) : inner ℝ (t^2 • a.2) u =
      -inner ℝ ((frameD D p.1 (t^2 • a.1)) (post D ε p)) (D.frame p.1 u) := by
    have h := inverse_tangent_pairing D hz (impulse D ε p) (impulse_is_tangent D hp ε) u
    rw [tangentEq,map_smul] at h
    exact h
  constructor
  · apply ext_inner_right ℝ
    intro u
    change inner ℝ (t^2 • a.2) u = inner ℝ (t^3 • normalCoeff D p.1 a.1 v W t β) u
    rw [pair u,postEq,post_factor]
    simp only [normalCoeff,map_smul,smul_apply,real_inner_smul_left,inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left]
    change -(t * (t^2 * inner ℝ ((frameD D p.1 a.1) (β • v+t • W)) (D.frame p.1 u))) =
      t^3 * -inner ℝ ((frameD D p.1 a.1) (β • v+t • W)) (D.frame p.1 u)
    ring
  · change inner ℝ v (t^2 • a.2) = t^4 * criticalCoeff D p.1 a.1 v W
    rw [real_inner_comm,pair v,postEq]
    simp only [criticalCoeff,map_add,map_smul,smul_apply,inner_add_left,real_inner_smul_left,
      frameD_diagonal D hy,mul_zero,zero_add]
    ring

#print axioms base_coefficient_eq
#print axioms normal_coefficients_eq
end EoS.R5.FermiCore

module
public import EoS.R5FermiPhysicalJets
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! R5-04. Differentiate the *given* inverse Fermi chart after the exact
normal Euler step. For a tangent impulse the critical-coordinate correction
only sees the part of the post-flip fiber orthogonal to the critical line. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Set Filter
open scoped ContDiff Topology
variable {m q d : ℕ}

def frameD (D : Data m q d) (y : Vec m) :=
  fderiv ℝ (fun z => (D.frame z).toContinuousLinearMap) y

theorem chart_deriv (D : Data m q d) {p : Pt m q} (hp : p∈D.chart.source) (u : Pt m q) :
    fderiv ℝ D.chart p u =
      fderiv ℝ D.gamma p.1 u.1 + ((frameD D p.1 u.1) p.2 + D.frame p.1 u.2) := by
  have hp' := hp
  rw [D.source_eq] at hp'
  have sg := (D.gamma_smooth.contDiffAt (D.flat.isOpen.mem_nhds hp'.1)).differentiableAt (by simp)
  have sn := (D.frame_smooth.contDiffAt (D.flat.isOpen.mem_nhds hp'.1)).differentiableAt (by simp)
  have g := sg.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜:=ℝ))
  have n := sn.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜:=ℝ))
  have h := g.add (n.clm_apply (hasFDerivAt_snd (𝕜:=ℝ)))
  change HasFDerivAt (fun z => D.gamma z.1 + D.frame z.1 z.2) _ p at h
  have eq : D.chart =ᶠ[𝓝 p] (fun z => D.gamma z.1 + D.frame z.1 z.2) := by
    filter_upwards [D.chart.open_source.mem_nhds hp] with u hu
    exact D.chart_eq u hu
  rw [eq.fderiv_eq,h.fderiv]
  simp [frameD,add_comm]

theorem frameD_diagonal (D : Data m q d) {y : Vec m} (hy : y∈D.flat.openSet) (u : Vec m)
    (v : Vec (q+1)) :
    inner ℝ ((frameD D y u) v) (D.frame y v) = 0 := by
  have sn := (D.frame_smooth.contDiffAt (D.flat.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have d := sn.hasFDerivAt.clm_apply (hasFDerivAt_const v y)
  have e := (d.inner ℝ d).fderiv
  have eq : (fun z => inner ℝ (D.frame z v) (D.frame z v)) =
      fun _ => inner ℝ v v := funext (fun z => (D.frame z).inner_map_map v v)
  change fderiv ℝ (fun z => inner ℝ (D.frame z v) (D.frame z v)) y = _ at e
  rw [eq,fderiv_fun_const] at e
  have ev := congrArg (fun L : Vec m →L[ℝ] ℝ => L u) e
  simp [real_inner_comm (D.frame y v)] at ev
  rw [real_inner_comm]
  unfold frameD
  linarith

theorem inverse_decomposition (D : Data m q d) {p : Pt m q} (hp : p∈D.chart.source)
    (τ : Vec d) :
    let a := fderiv ℝ D.chart.symm (D.chart p) τ
    τ = fderiv ℝ D.gamma p.1 a.1 + ((frameD D p.1 a.1) p.2 + D.frame p.1 a.2) := by
  let z := D.chart p
  have hz : z∈D.chart.target := D.chart.map_source hp
  have eq : D.chart ∘ D.chart.symm =ᶠ[𝓝 z] id := by
    filter_upwards [D.chart.open_target.mem_nhds hz] with v hv
    exact D.chart.right_inv hv
  have inv := (D.inverse_smooth.contDiffAt (D.chart.open_target.mem_nhds hz)).differentiableAt (by simp)
  have a : D.chart.symm z=p := D.chart.left_inv hp
  have dif := (chart_smooth D hp).differentiableAt (by simp)
  have fd := eq.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (a.symm ▸ dif) inv,fderiv_id] at fd
  have val := congrArg (fun L : Vec d →L[ℝ] Vec d => L τ) fd
  change fderiv ℝ D.chart (D.chart.symm z) (fderiv ℝ D.chart.symm z τ) = τ at val
  rw [a,chart_deriv D hp] at val
  exact val.symm

/-- Solve the entire normal row of the inverse chart on a physical tangent
impulse. This identity holds at the actual shifted fiber, not just at zero. -/
theorem inverse_tangent_pairing (D : Data m q d) {p : Pt m q} (hp : p∈D.chart.source)
    (τ : Vec d) (orth : ∀ b, inner ℝ τ (D.frame p.1 b) = 0) (b : Vec (q+1)) :
    let a := fderiv ℝ D.chart.symm (D.chart p) τ
    inner ℝ a.2 b = -inner ℝ ((frameD D p.1 a.1) p.2) (D.frame p.1 b) := by
  have hy : p.1∈D.flat.openSet := (D.source_eq ▸ hp).1
  let a := fderiv ℝ D.chart.symm (D.chart p) τ
  have h := congrArg (fun z => inner ℝ z (D.frame p.1 b)) (inverse_decomposition D hp τ)
  change inner ℝ τ (D.frame p.1 b) =
    inner ℝ (fderiv ℝ D.gamma p.1 a.1 + ((frameD D p.1 a.1) p.2 + D.frame p.1 a.2)) (D.frame p.1 b) at h
  rw [orth b,inner_add_left,inner_add_left,D.orthogonal p.1 hy,zero_add,(D.frame p.1).inner_map_map] at h
  change inner ℝ a.2 b = _
  linarith

/-- Rank-one cancellation in the inverse chart. The final bound requires no
special choice of the normal basis. A stable post-flip defect O(δ²) times
a tangential shift O(δ²) gives a critical error O(δ⁴). -/
theorem inverse_critical_bound (D : Data m q d) {p : Pt m q} (hp : p∈D.chart.source)
    (τ : Vec d) (orth : ∀ b, inner ℝ τ (D.frame p.1 b) = 0) (v w : Vec (q+1))
    (x : ℝ) (split : p.2 = x • v+w) (unit : ‖v‖=1) :
    let a := fderiv ℝ D.chart.symm (D.chart p) τ
    |inner ℝ a.2 v| ≤ ‖frameD D p.1‖ * ‖a.1‖ * ‖w‖ := by
  let a := fderiv ℝ D.chart.symm (D.chart p) τ
  have h := inverse_tangent_pairing D hp τ orth v
  change inner ℝ a.2 v = -inner ℝ ((frameD D p.1 a.1) p.2) (D.frame p.1 v) at h
  have hy : p.1∈D.flat.openSet := (D.source_eq ▸ hp).1
  rw [split,map_add,map_smul,inner_add_left,real_inner_smul_left,frameD_diagonal D hy,mul_zero,zero_add] at h
  change |inner ℝ a.2 v| ≤ _
  rw [h,abs_neg]
  have bd := abs_real_inner_le_norm ((frameD D p.1 a.1) w) (D.frame p.1 v)
  rw [(D.frame p.1).norm_map,unit,mul_one] at bd
  exact bd.trans (((frameD D p.1 a.1).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((frameD D p.1).le_opNorm _) (norm_nonneg _)))

theorem inverse_stable_bound (D : Data m q d) {p : Pt m q} (hp : p∈D.chart.source)
    (τ : Vec d) (orth : ∀ b, inner ℝ τ (D.frame p.1 b) = 0) :
    let a := fderiv ℝ D.chart.symm (D.chart p) τ
    ‖a.2‖ ≤ ‖frameD D p.1‖ * ‖a.1‖ * ‖p.2‖ := by
  let a := fderiv ℝ D.chart.symm (D.chart p) τ
  have h := inverse_tangent_pairing D hp τ orth a.2
  change inner ℝ a.2 a.2 = -inner ℝ ((frameD D p.1 a.1) p.2) (D.frame p.1 a.2) at h
  rw [real_inner_self_eq_norm_sq] at h
  have bd := abs_real_inner_le_norm ((frameD D p.1 a.1) p.2) (D.frame p.1 a.2)
  rw [(D.frame p.1).norm_map] at bd
  have q := ((frameD D p.1 a.1).le_opNorm p.2).trans
    (mul_le_mul_of_nonneg_right ((frameD D p.1).le_opNorm a.1) (norm_nonneg _))
  change ‖a.2‖ ≤ _
  by_cases hn : ‖a.2‖=0
  · rw [hn]; positivity
  · have sh := bd.trans (mul_le_mul_of_nonneg_right q (norm_nonneg a.2))
    have ab := neg_le_abs (inner ℝ ((frameD D p.1 a.1) p.2) (D.frame p.1 a.2))
    apply le_of_mul_le_mul_right (a:=‖a.2‖) _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))
    nlinarith only [h,sh,ab]

#print axioms frameD_diagonal
#print axioms inverse_tangent_pairing
#print axioms inverse_critical_bound
#print axioms inverse_stable_bound
end EoS.R5.FermiCore

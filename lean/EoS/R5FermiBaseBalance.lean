module
public import EoS.R5FermiForce
public import EoS.R5FermiInverseNormal

/-! R5-04. Pair the base component of the post-normal inverse linearization
with every tangent test. Subtract the metric reference increment exactly
before estimating either the shape or the connection term. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Set Filter
open scoped ContDiff Topology
variable {m q d : ℕ}

private theorem force_covector (D : Data m q d) {p : Pt m q} (hp : p∈D.chart.source)
    (ε : ℝ) (u : Pt m q) :
    inner ℝ (ambientForce D ε p) (fderiv ℝ D.chart p u) =
      fderiv ℝ (Flat.loss D.flat ε) p u := by
  let f := fun z => D.g z+ε*D.h z
  have tz := D.chart.open_target.mem_nhds (D.chart.map_source hp)
  have dg := (D.g_smooth.contDiffAt tz).differentiableAt (by simp)
  have dh := (D.h_smooth.contDiffAt tz).differentiableAt (by simp)
  have sum := dg.hasFDerivAt.add (dh.hasFDerivAt.const_smul ε)
  have eq : f ∘ D.chart =ᶠ[𝓝 p] Flat.loss D.flat ε := by
    filter_upwards [D.chart.open_source.mem_nhds hp] with p hp
    simp [f,Flat.loss,Function.comp_apply,D.pull_g _ hp,D.pull_h _ hp]
  change HasFDerivAt f _ (D.chart p) at sum
  have fd := eq.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ sum.differentiableAt ((chart_smooth D hp).differentiableAt (by simp))] at fd
  have val := congrArg (fun L : Pt m q →L[ℝ] ℝ => L u) fd
  change fderiv ℝ f (D.chart p) (fderiv ℝ D.chart p u) = _ at val
  rw [sum.fderiv] at val
  unfold ambientForce
  rw [inner_add_left,real_inner_smul_left,Flat.grad_pairing,Flat.grad_pairing]
  exact val

/-- The non-projected base size is recovered by the inverse Gram matrix;
this pairing already subtracts the full reference base step. -/
theorem base_balance (D : Data m q d) {p : Pt m q} (hp : p∈D.chart.source)
    (ε : ℝ) (hz : (p.1,post D ε p)∈D.chart.source) (u : Vec m) :
    let a := fderiv ℝ D.chart.symm (D.chart (p.1,post D ε p)) (impulse D ε p)
    Robust.pairing D.metric p.1 a.1 u +
        inner ℝ (Flat.grad (fun y => Flat.loss D.flat ε (y,p.2)) p.1) u =
      - inner ℝ ((frameD D p.1 a.1) (post D ε p)) (fderiv ℝ D.gamma p.1 u) +
        inner ℝ (ambientForce D ε p) ((frameD D p.1 u) p.2) := by
  let a := fderiv ℝ D.chart.symm (D.chart (p.1,post D ε p)) (impulse D ε p)
  have hy : p.1∈D.flat.openSet := (D.source_eq ▸ hp).1
  have eg := force_covector D hp ε (u,0)
  rw [chart_deriv D hp] at eg
  change inner ℝ _ (fderiv ℝ D.gamma p.1 u + ((frameD D p.1 u) p.2 + D.frame p.1 0)) = _ at eg
  rw [map_zero,add_zero,inner_add_right] at eg
  have sm : ContDiff ℝ ∞ (Flat.loss D.flat ε) := D.flat.smoothG.add (contDiff_const.mul D.flat.smoothH)
  have slice := Flat.SharpStep.slice_tangent sm p.1 u p.2
  change fderiv ℝ (fun y => Flat.loss D.flat ε (y,p.2)) p.1 u = fderiv ℝ (Flat.loss D.flat ε) p (u,0) at slice
  have inv := inverse_decomposition D hz (impulse D ε p)
  have dec := congrArg (fun z => inner ℝ z (fderiv ℝ D.gamma p.1 u)) inv
  change inner ℝ (impulse D ε p) (fderiv ℝ D.gamma p.1 u) =
    inner ℝ (fderiv ℝ D.gamma p.1 a.1 + ((frameD D p.1 a.1) (post D ε p) + D.frame p.1 a.2)) (fderiv ℝ D.gamma p.1 u) at dec
  have ortho (w : Vec (q+1)) : inner ℝ (D.frame p.1 w) (fderiv ℝ D.gamma p.1 u)=0 :=
    (real_inner_comm _ _).trans (D.orthogonal p.1 hy u w)
  rw [impulse,inner_sub_left,ortho,zero_sub,inner_add_left,inner_add_left,ortho,add_zero,← D.induced p.1 hy] at dec
  change Robust.pairing D.metric p.1 a.1 u + _ = _
  rw [Flat.grad_pairing,slice]
  linarith

/-- With A the normal leading force and w the stable input, the pure
critical square vanishes *before taking an estimate*. -/
theorem connection_split (D : Data m q d) {y : Vec m} (hy : y∈D.flat.openSet)
    (u : Vec m) (v w : Vec (q+1)) (F : Vec d) (t a b : ℝ) :
    inner ℝ ((t*a) • D.frame y v + t^2 • F) ((frameD D y u) ((t*b) • v+t^2 • w)) =
      t^3 * (a*inner ℝ (D.frame y v) ((frameD D y u) w) +
        b*inner ℝ F ((frameD D y u) v) + t*inner ℝ F ((frameD D y u) w)) := by
  have zero := (real_inner_comm _ _).trans (frameD_diagonal D hy u v)
  simp only [map_add,map_smul,inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,zero,mul_zero]
  ring

#print axioms base_balance
#print axioms connection_split
end EoS.R5.FermiCore

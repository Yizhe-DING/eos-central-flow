module
public import EoS.R5FermiPhysicalJets
public import EoS.R5FermiCoreOrbit
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! R5-04. Identify the full ambient Hessian at the valley in the supplied
physical frame, including both mixed blocks. No eigenframe choice is needed. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Set Filter
open scoped ContDiff Topology
variable {m q d n : ℕ}

private theorem grad_smooth_at {f : Vec n → ℝ} {z : Vec n} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (Flat.grad f) z := by
  let I := (InnerProductSpace.toDual ℝ (Vec n)).symm.toContinuousLinearEquiv
  have eq : Flat.grad f = I.toContinuousLinearMap ∘ fderiv ℝ f := funext (Flat.grad_riesz f)
  rw [eq]
  exact I.toContinuousLinearMap.contDiff.contDiffAt.comp z (hf.fderiv_right (by simp))

private theorem grad_deriv_form {f : Vec n → ℝ} {z : Vec n} (hf : ContDiffAt ℝ ∞ f z)
    (u w : Vec n) : inner ℝ (fderiv ℝ (Flat.grad f) z u) w =
      fderiv ℝ (fderiv ℝ f) z u w := by
  let I := (InnerProductSpace.toDual ℝ (Vec n)).symm.toContinuousLinearEquiv
  have sm := hf.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  have lin := I.toContinuousLinearMap.hasFDerivAt.comp z (sm.differentiableAt (by simp)).hasFDerivAt
  have eq : Flat.grad f = I.toContinuousLinearMap ∘ fderiv ℝ f := funext (Flat.grad_riesz f)
  rw [eq,lin.fderiv]
  exact InnerProductSpace.toDual_symm_apply

private theorem grad_deriv_symmetric {f : Vec n → ℝ} {z : Vec n} (hf : ContDiffAt ℝ ∞ f z)
    (u w : Vec n) : inner ℝ (fderiv ℝ (Flat.grad f) z u) w =
      inner ℝ (fderiv ℝ (Flat.grad f) z w) u := by
  rw [grad_deriv_form hf,grad_deriv_form hf]
  exact hf.isSymmSndFDerivAt (by simp) _ _

private theorem chart_origin (D : Data m q d) {y : Vec m} (hy : y∈D.flat.openSet) :
    D.chart (y,0) = D.gamma y := by simpa using D.chart_eq (y,0) (source_zero D hy)

/-- The ambient Hessian kills every tangent displacement. -/
theorem hessian_tangent_zero (D : Data m q d) {y : Vec m} (hy : y∈D.flat.openSet)
    (u : Vec m) :
    fderiv ℝ (Flat.grad D.g) (D.gamma y) (fderiv ℝ D.gamma y u) = 0 := by
  have ht := D.chart.map_source (source_zero D hy)
  rw [chart_origin D hy] at ht
  have gg := grad_smooth_at (D.g_smooth.contDiffAt (D.chart.open_target.mem_nhds ht))
  have sg := D.gamma_smooth.contDiffAt (D.flat.isOpen.mem_nhds hy)
  have eq : Flat.grad D.g ∘ D.gamma =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [D.flat.isOpen.mem_nhds hy] with z hz
    simpa [Function.comp_def,chart_origin D hz] using grad_zero D hz
  have fd := eq.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (gg.differentiableAt (by simp)) (sg.differentiableAt (by simp))] at fd
  simp only [fderiv_fun_const] at fd
  exact congrArg (fun L : _ →L[ℝ] _ => L u) fd

/-- All stable and critical normal-normal Hessian coefficients are those of
the original coordinate potential. -/
theorem hessian_normal_pairing (D : Data m q d) {y : Vec m} (hy : y∈D.flat.openSet)
    (u w : Vec (q+1)) :
    inner ℝ (fderiv ℝ (Flat.grad D.g) (D.gamma y) (D.frame y u)) (D.frame y w) =
    inner ℝ (Flat.Spectrum.hessian D.flat y u) w := by
  have ht := D.chart.map_source (source_zero D hy)
  rw [chart_origin D hy] at ht
  have gg := grad_smooth_at (D.g_smooth.contDiffAt (D.chart.open_target.mem_nhds ht))
  let f := fun ξ : Vec (q+1) => D.flat.g (y,ξ)
  have sm : ContDiff ℝ ∞ f := D.flat.smoothG.comp (contDiff_const.prodMk contDiff_id)
  let A := (D.frame y).toContinuousLinearMap
  have d1 := ((D.frame y).toContinuousLinearMap.hasFDerivAt (x:=(0:Vec (q+1)))).const_add (D.gamma y)
  have d2 : HasFDerivAt (Flat.grad D.g) (fderiv ℝ (Flat.grad D.g) (D.gamma y))
      (D.gamma y+A 0) := by simpa using (gg.differentiableAt (by simp)).hasFDerivAt
  have gd := d2.comp (f:=fun ξ => D.gamma y+A ξ) (0 : Vec (q+1)) d1
  have g1 := (innerSL ℝ (D.frame y w)).hasFDerivAt.comp (0 : Vec (q+1)) gd
  have g2 := (innerSL ℝ w).hasFDerivAt.comp _
    ((grad_smooth_at (sm.contDiffAt (x:=0))).differentiableAt (by simp)).hasFDerivAt
  have eq : (fun ξ => inner ℝ (D.frame y w) (Flat.grad D.g (D.gamma y+D.frame y ξ))) =ᶠ[𝓝 (0:Vec (q+1))]
      (fun ξ => inner ℝ w (Flat.grad f ξ)) := by
    filter_upwards [Metric.ball_mem_nhds (0:Vec (q+1)) D.radius_pos] with ξ hξ
    have hp : (y,ξ)∈D.chart.source := D.source_eq ▸ ⟨hy,hξ⟩
    have h := normal_gradient D hp 0 w
    simpa [D.chart_eq _ hp,Flat.loss,real_inner_comm (D.frame y w),real_inner_comm w,f] using h
  change HasFDerivAt (fun ξ => inner ℝ (D.frame y w) (Flat.grad D.g (D.gamma y+D.frame y ξ))) _ _ at g1
  change HasFDerivAt (fun ξ => inner ℝ w (Flat.grad f ξ)) _ _ at g2
  have hd := g1.unique (g2.congr_of_eventuallyEq eq)
  have ev := congrArg (fun L : Vec (q+1) →L[ℝ] ℝ => L u) hd
  change inner ℝ (D.frame y w) (fderiv ℝ (Flat.grad D.g) (D.gamma y) (D.frame y u)) =
    inner ℝ w (fderiv ℝ (Flat.grad f) 0 u) at ev
  rw [real_inner_comm,ev,real_inner_comm,grad_deriv_form sm.contDiffAt,Flat.Spectrum.hessian_inner]

/-- Equality as ambient vectors, proved by testing on the tangent/normal
direct sum from the inverse chart. -/
theorem hessian_normal (D : Data m q d) {y : Vec m} (hy : y∈D.flat.openSet) (u : Vec (q+1)) :
    fderiv ℝ (Flat.grad D.g) (D.gamma y) (D.frame y u) = D.frame y (Flat.Spectrum.hessian D.flat y u) := by
  have ht := D.chart.map_source (source_zero D hy)
  rw [chart_origin D hy] at ht
  have gg := D.g_smooth.contDiffAt (D.chart.open_target.mem_nhds ht)
  apply ext_inner_right ℝ
  intro b
  obtain ⟨z,w,rfl⟩ := span_at_zero D hy b
  rw [inner_add_right,inner_add_right,grad_deriv_symmetric gg _ (fderiv ℝ D.gamma y z),
    hessian_tangent_zero D hy,inner_zero_left,real_inner_comm (fderiv ℝ D.gamma y z) (D.frame y (Flat.Spectrum.hessian D.flat y u)),
    D.orthogonal y hy,zero_add,zero_add,hessian_normal_pairing D hy,(D.frame y).inner_map_map]

#print axioms hessian_tangent_zero
#print axioms hessian_normal_pairing
#print axioms hessian_normal
end EoS.R5.FermiCore

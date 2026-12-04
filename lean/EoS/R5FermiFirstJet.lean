module
public import EoS.R5FermiHessian
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! R5-04. The first fiber derivative of the complete Fermi remainder
vanishes on the zero section in every supplied frame. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Set Filter
open scoped ContDiff Topology
variable {m q d : ℕ}

private theorem origin_eq (D : Data m q d) {y : Vec m} (hy : y∈D.flat.openSet) :
    D.chart (y,0) = D.gamma y := by simpa using D.chart_eq (y,0) (source_zero D hy)

/-- The inverse chart differentiates a normal displacement into a pure
fiber displacement; this is also true at nonzero fiber points. -/
theorem inverse_normal (D : Data m q d) {p : Pt m q} (hp : p∈D.chart.source) (u : Vec (q+1)) :
    fderiv ℝ D.chart.symm (D.chart p) (D.frame p.1 u) = (0,u) := by
  let z := D.chart p
  have smooth := D.inverse_smooth.contDiffAt (D.chart.open_target.mem_nhds (D.chart.map_source hp))
  have reg : HasFDerivAt D.chart.symm (fderiv ℝ D.chart.symm z) (z+D.frame p.1 0) := by
    simpa using (smooth.differentiableAt (by simp)).hasFDerivAt
  have d := reg.comp (f:=fun a => z+D.frame p.1 a) (0:Vec (q+1))
    (((D.frame p.1).toContinuousLinearMap.hasFDerivAt (x:=0)).const_add z)
  have f : Continuous (fun a : Vec (q+1) => (p.1,p.2+a)) := by fun_prop
  have hh : ∀ᶠ a : Vec (q+1) in 𝓝 0, (p.1,p.2+a)∈D.chart.source :=
    f.continuousAt (by simpa using D.chart.open_source.mem_nhds hp)
  have eq : D.chart.symm ∘ (fun a => z+D.frame p.1 a) =ᶠ[𝓝 (0:Vec (q+1))]
      (fun a => (p.1,p.2+a)) := hh.mono (fun a h => fiber_translation D hp h)
  have d' := (hasFDerivAt_const (𝕜:=ℝ) p.1 (0:Vec (q+1))).prodMk ((hasFDerivAt_id (0:Vec (q+1))).const_add p.2)
  have e := d.unique (d'.congr_of_eventuallyEq eq)
  exact congrArg (fun L : _ →L[ℝ] Pt m q => L u) e

abbrev linearNormalStep (D : Data m q d) (y : Vec m) : Vec (q+1) →L[ℝ] Pt m q :=
  (ContinuousLinearMap.inr ℝ (Vec m) (Vec (q+1))).comp
    (ContinuousLinearMap.id ℝ _ - Flat.Spectrum.hessian D.flat y)

/-- First normal derivative of the conjugated *physical* map at zero tilt. -/
theorem physical_fiber_deriv (D : Data m q d) {y : Vec m} (hy : y∈D.flat.openSet) :
    HasFDerivAt (fun ξ => D.chart.symm (gd D 0 (D.chart (y,ξ)))) (linearNormalStep D y) 0 := by
  let z := D.gamma y
  let A := (D.frame y).toContinuousLinearMap
  have hc : D.chart (y,0)=z := origin_eq D hy
  have hz : z∈D.chart.target := hc ▸ D.chart.map_source (source_zero D hy)
  have ig : ContDiffAt ℝ ∞ D.g z := D.g_smooth.contDiffAt (D.chart.open_target.mem_nhds hz)
  have gg : ContDiffAt ℝ ∞ (Flat.grad D.g) z := by
    let I := (InnerProductSpace.toDual ℝ (Vec d)).symm.toContinuousLinearEquiv
    have eq : Flat.grad D.g = I.toContinuousLinearMap ∘ fderiv ℝ D.g := funext (Flat.grad_riesz D.g)
    rw [eq]
    exact I.toContinuousLinearMap.contDiff.contDiffAt.comp z (ig.fderiv_right (by simp))
  have fixed : gd D 0 z = z := by
    have g0 : Flat.grad D.g z = 0 := hc ▸ grad_zero D hy
    simp [gd,g0]
  have egd : gd D 0 = fun a => a-Flat.grad D.g a := by funext a; simp [gd]
  have eq : (fun ξ => D.chart (y,ξ)) =ᶠ[𝓝 (0:Vec (q+1))] fun ξ => z+A ξ := by
    filter_upwards [Metric.ball_mem_nhds (0:Vec (q+1)) D.radius_pos] with ξ h
    exact D.chart_eq _ (D.source_eq ▸ ⟨hy,h⟩)
  have dn : HasFDerivAt (fun ξ => D.chart (y,ξ)) A (0:Vec (q+1)) :=
    (A.hasFDerivAt.const_add z).congr_of_eventuallyEq eq
  have stepD := (hasFDerivAt_id z).sub (gg.differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt (fun a => a-Flat.grad D.g a) _ z at stepD
  rw [← egd] at stepD
  have inv := (D.inverse_smooth.contDiffAt (D.chart.open_target.mem_nhds hz)).differentiableAt (by simp)
  have da : HasFDerivAt (gd D 0) (ContinuousLinearMap.id ℝ _ - fderiv ℝ (Flat.grad D.g) z) (D.chart (y,0)) := hc.symm ▸ stepD
  have sg := da.comp (f:=fun a => D.chart (y,a)) 0 dn
  have ii : HasFDerivAt D.chart.symm (fderiv ℝ D.chart.symm z) (gd D 0 (D.chart (y,0))) := by
    rw [hc,fixed]; exact inv.hasFDerivAt
  apply (ii.comp 0 sg).congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  change fderiv ℝ D.chart.symm z (A u - fderiv ℝ (Flat.grad D.g) z (A u)) = (0,u-Flat.Spectrum.hessian D.flat y u)
  have normal : fderiv ℝ (Flat.grad D.g) z (A u) = D.frame y (Flat.Spectrum.hessian D.flat y u) := hessian_normal D hy u
  rw [normal]
  change fderiv ℝ D.chart.symm z (D.frame y u-D.frame y _) = _
  rw [← map_sub,← hc,inverse_normal D (source_zero D hy)]

private theorem horizontal_deriv_zero (D : Flat.Data m q) {y : Vec m} (hy : y∈D.openSet) :
    HasFDerivAt (𝕜:=ℝ) (fun ξ => Flat.grad (fun z => D.g (z,ξ)) y) 0 (0:Vec (q+1)) := by
  rw [← hasFDerivWithinAt_univ,hasFDerivWithinAt_piLp]
  intro i
  let e : Vec m := EuclideanSpace.single i 1
  let g := Flat.SharpStep.dir D.g (e,0)
  have dg := (Flat.SharpStep.smooth_dir D.smoothG (e,0)).differentiable (by simp) (y,0)
  have gf := dg.hasFDerivAt.comp (0:Vec (q+1)) ((hasFDerivAt_const y 0).prodMk (hasFDerivAt_id 0))
  have eq : (fun ξ => Flat.grad (fun z => D.g (z,ξ)) y i) =
      fun ξ => g (y,ξ) := funext (fun ξ => Flat.SharpStep.slice_tangent D.smoothG y e ξ)
  rw [eq]
  apply HasFDerivAt.hasFDerivWithinAt
  apply gf.congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  exact Flat.SharpStep.tangent_normal_zero D y hy e u

private theorem reference_fiber_deriv (D : Data m q d) {y : Vec m} (hy : y∈D.flat.openSet) :
    HasFDerivAt (fun ξ => Robust.step (reference D) 0 (y,ξ)) (linearNormalStep D y) (0:Vec (q+1)) := by
  let f := fun ξ : Vec (q+1) => D.flat.g (y,ξ)
  have sf := D.flat.smoothG.comp (contDiff_const (c:=y) |>.prodMk (contDiff_id (E:=Vec (q+1))))
  have dH := (sf.fderiv_right (by simp : (∞:WithTop ℕ∞)+1≤∞)).differentiable (by simp) 0
  let I := (InnerProductSpace.toDual ℝ (Vec (q+1))).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have dn : HasFDerivAt (Flat.grad f) (Flat.Spectrum.hessian D.flat y) 0 := by
    have eq : Flat.grad f = I ∘ fderiv ℝ f := funext (Flat.grad_riesz f)
    rw [eq]; exact I.hasFDerivAt.comp _ dH.hasFDerivAt
  let G := (D.metric.gram y).symm.toContinuousLinearMap
  have db := G.hasFDerivAt.comp _ (horizontal_deriv_zero D.flat hy)
  have der := ((hasFDerivAt_const y 0).sub db).prodMk ((hasFDerivAt_id 0).sub dn)
  have eq : (fun ξ => Robust.step (reference D) 0 (y,ξ)) =
      fun ξ => (y-G (Flat.grad (fun z => D.flat.g (z,ξ)) y),ξ-Flat.grad f ξ) := by
    funext ξ; simp [Robust.step,reference,Robust.metricGrad,Flat.loss,G,f]
  rw [eq]
  apply der.congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  change (0-G 0,u-Flat.Spectrum.hessian D.flat y u) = _
  simp [linearNormalStep]

theorem remainder_fiber_first_zero (D : Data m q d) {y : Vec m} (hy : y∈D.flat.openSet) :
    HasFDerivAt (𝕜:=ℝ) (fun ξ => remainder D 0 (y,ξ)) 0 (0:Vec (q+1)) := by
  exact ((physical_fiber_deriv D hy).sub (reference_fiber_deriv D hy)).congr_fderiv (sub_self _)

#print axioms inverse_normal
#print axioms physical_fiber_deriv
#print axioms remainder_fiber_first_zero
end EoS.R5.FermiCore

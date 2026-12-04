module
public import EoS.R5FermiFirstJet

/-! R5-04. The first tilt derivative of the complete Fermi remainder vanishes
on the valley. This calculation includes the full induced metric and all
normal and base components of the ambient tilt. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Set Filter
open scoped ContDiff Topology
variable {m q d n : ℕ}

theorem inverse_valley (D : Data m q d) {y : Vec m} (hy : y∈D.flat.openSet) (u : Pt m q) :
    fderiv ℝ D.chart.symm (D.chart (y,0)) (fderiv ℝ D.gamma y u.1 + D.frame y u.2) = u := by
  let p : Pt m q := (y,0)
  have hp := source_zero D hy
  have inv := (D.inverse_smooth.contDiffAt (D.chart.open_target.mem_nhds (D.chart.map_source hp))).differentiableAt (by simp)
  have dif := (chart_smooth D hp).differentiableAt (by simp)
  have eq : D.chart.symm ∘ D.chart =ᶠ[𝓝 p] id := by
    filter_upwards [D.chart.open_source.mem_nhds hp] with p hp
    exact D.chart.left_inv hp
  have fd := eq.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ inv dif,fderiv_id] at fd
  have a := congrArg (fun L : Pt m q →L[ℝ] _ => L u) fd
  change fderiv ℝ D.chart.symm (D.chart (y,0)) (fderiv ℝ D.chart (y,0) u) = u at a
  rwa [chart_deriv_zero D hy] at a

/-- At zero normal displacement the Cartesian tilt is precisely the metric
base gradient plus the normal gradient of the coordinate tilt. -/
theorem inverse_tilt (D : Data m q d) {y : Vec m} (hy : y∈D.flat.openSet) :
    fderiv ℝ D.chart.symm (D.chart (y,0)) (Flat.grad D.h (D.chart (y,0))) =
      (Robust.metricGrad D.metric (Flat.hV D.flat) y,
       Flat.grad (fun ξ => D.flat.h (y,ξ)) 0) := by
  let p : Pt m q := (y,0)
  let z := D.chart p
  let th := Flat.grad D.h z
  have hp := source_zero D hy
  have inv := (D.h_smooth.contDiffAt (D.chart.open_target.mem_nhds (D.chart.map_source hp))).differentiableAt (by simp)
  have dif := (chart_smooth D hp).differentiableAt (by simp)
  have eq : D.h ∘ D.chart =ᶠ[𝓝 p] D.flat.h := by
    filter_upwards [D.chart.open_source.mem_nhds hp] with u hu
    exact D.pull_h u hu
  have fd := eq.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ inv dif] at fd
  have test (u : Pt m q) :
      inner ℝ th (fderiv ℝ D.gamma y u.1 + D.frame y u.2) = fderiv ℝ D.flat.h p u := by
    have a := congrArg (fun L : Pt m q →L[ℝ] ℝ => L u) fd
    change fderiv ℝ D.h z (fderiv ℝ D.chart (y,0) u) = _ at a
    rwa [chart_deriv_zero D hy,← Flat.grad_pairing] at a
  obtain ⟨b,c,hbc⟩ := span_at_zero D hy th
  have n : c = Flat.grad (fun ξ => D.flat.h (y,ξ)) 0 := by
    apply ext_inner_right ℝ
    intro w
    have h := test (0,w)
    change inner ℝ th (fderiv ℝ D.gamma y 0 + D.frame y w) = _ at h
    rw [map_zero,zero_add,hbc,inner_add_left,D.orthogonal y hy,zero_add,(D.frame y).inner_map_map] at h
    rw [Flat.grad_pairing]
    exact h.trans (Flat.SharpStep.slice_normal D.flat.smoothH y 0 w).symm
  have t : D.metric.gram y b = Flat.grad (Flat.hV D.flat) y := by
    apply ext_inner_right ℝ
    intro w
    have h := test (w,0)
    change inner ℝ th (fderiv ℝ D.gamma y w + D.frame y 0) = _ at h
    rw [map_zero,add_zero,hbc,inner_add_left,
      real_inner_comm (fderiv ℝ D.gamma y w) (D.frame y c),D.orthogonal y hy,add_zero,← D.induced y hy b w] at h
    rw [Flat.grad_pairing,← D.metric.symm y hy]
    exact h.trans (Flat.SharpStep.slice_tangent D.flat.smoothH y w 0).symm
  have base : b = Robust.metricGrad D.metric (Flat.hV D.flat) y := by
    unfold Robust.metricGrad
    rw [← t,ContinuousLinearEquiv.symm_apply_apply]
  change fderiv ℝ D.chart.symm (D.chart (y,0)) th = _
  rw [hbc,inverse_valley D hy (b,c),base,n]

private theorem grad_linear (f h : Vec n → ℝ) (z : Vec n) (ε : ℝ)
    (df : DifferentiableAt ℝ f z) (dh : DifferentiableAt ℝ h z) :
    Flat.grad (fun t => f t+ε*h t) z = Flat.grad f z+ε • Flat.grad h z := by
  have eq := df.hasFDerivAt.add (dh.hasFDerivAt.const_smul ε)
  simp_rw [Flat.grad_riesz]
  rw [show (fun t => f t+ε*h t) = f + ε • h from rfl,eq.fderiv,map_add,map_smul]

theorem remainder_tilt_first_zero (D : Data m q d) {y : Vec m} (hy : y∈D.flat.openSet) :
    HasDerivAt (fun ε => remainder D ε (y,0)) 0 0 := by
  let p : Pt m q := (y,0)
  let z := D.chart p
  let th := Flat.grad D.h z
  let b := Robust.metricGrad D.metric (Flat.hV D.flat) y
  let c := Flat.grad (fun ξ => D.flat.h (y,ξ)) 0
  have hp := source_zero D hy
  have tz := D.chart.open_target.mem_nhds (D.chart.map_source hp)
  have dg := (D.g_smooth.contDiffAt tz).differentiableAt (by simp)
  have dh := (D.h_smooth.contDiffAt tz).differentiableAt (by simp)
  have eqg : (fun ε => gd D ε z) = fun ε => z-ε • th := by
    funext ε
    unfold gd
    rw [grad_linear _ _ z ε dg dh,grad_zero D hy,zero_add]
  have physical : HasDerivAt (fun ε => D.chart.symm (gd D ε z)) (-(b,c)) 0 := by
    have ds : HasDerivAt (fun ε : ℝ => z-ε • th) (-th) 0 := by
      have da := (hasDerivAt_const (0:ℝ) z).sub ((hasDerivAt_id (0:ℝ)).smul_const th)
      rw [one_smul,zero_sub] at da
      exact da
    rw [← eqg] at ds
    have atz : gd D 0 z = z := by simpa using congrFun eqg 0
    have di : HasFDerivAt D.chart.symm (fderiv ℝ D.chart.symm z) (gd D 0 z) := by
      rw [atz]
      exact ((D.inverse_smooth.contDiffAt tz).differentiableAt (by simp)).hasFDerivAt
    have out := di.comp_hasDerivAt (f:=fun ε => gd D ε z) (0:ℝ) ds
    rw [map_neg,inverse_tilt D hy] at out
    exact out
  have gz : Flat.grad (fun u => D.flat.g (u,0)) y = 0 := by
    apply ext_inner_right ℝ
    intro w
    rw [Flat.grad_pairing,inner_zero_left]
    exact (Flat.SharpStep.slice_tangent D.flat.smoothG y w 0).trans (Flat.SharpStep.tangent_zero D.flat y hy w)
  have eqr (ε : ℝ) : Robust.step (reference D) ε p = (y-ε • b,0-ε • c) := by
    have gB := D.flat.smoothG.comp (contDiff_id.prodMk (contDiff_const (c:=(0:Vec (q+1)))))
    have hB := D.flat.smoothH.comp (contDiff_id.prodMk (contDiff_const (c:=(0:Vec (q+1)))))
    have gN := D.flat.smoothG.comp ((contDiff_const (c:=y)).prodMk contDiff_id)
    have hN := D.flat.smoothH.comp ((contDiff_const (c:=y)).prodMk contDiff_id)
    change (y-(D.metric.gram y).symm (Flat.grad (fun u => D.flat.g (u,0)+ε*D.flat.h (u,0)) y)+0,
      (0:Vec (q+1))-Flat.grad (fun u => D.flat.g (y,u)+ε*D.flat.h (y,u)) 0+0) = _
    rw [grad_linear (fun u => D.flat.g (u,0)) (fun u => D.flat.h (u,0)) y ε (gB.differentiable (by simp) _) (hB.differentiable (by simp) _),
      grad_linear (fun u => D.flat.g (y,u)) (fun u => D.flat.h (y,u)) 0 ε (gN.differentiable (by simp) _) (hN.differentiable (by simp) _),
      gz,(D.flat.flat y hy).2,zero_add,zero_add,map_smul,add_zero,add_zero]
    rfl
  have ref : HasDerivAt (fun ε => Robust.step (reference D) ε p) (-(b,c)) 0 := by
    simp_rw [eqr]
    simpa using ((hasDerivAt_const (0:ℝ) y).sub ((hasDerivAt_id (0:ℝ)).smul_const b)).prodMk
      ((hasDerivAt_const (0:ℝ) (0:Vec (q+1))).sub ((hasDerivAt_id (0:ℝ)).smul_const c))
  have final := physical.sub ref
  rw [sub_self] at final
  exact final

#print axioms inverse_tilt
#print axioms remainder_tilt_first_zero
end EoS.R5.FermiCore

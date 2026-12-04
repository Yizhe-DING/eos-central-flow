module
public import EoS.R5FermiFactorAlgebra

/-! R5-04. Target: joint smoothness at the zero section of the actual
coordinate remainder. Progress: apply the exact physical step decomposition.
Next: use the result in the local split criterion. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Fermi.Weighted Set Filter
open scoped ContDiff Topology
variable {m q d : ℕ}

private theorem base_grad_smooth (D : Data m q d) {y : Vec m} (hy : y ∈ D.flat.openSet) :
    ContDiffAt ℝ ∞ (fun p : State m q => baseGrad D p.2 p.1) ((y,0),0) := by
  let c : State m q := ((y,0),0)
  let g (p : State m q) (z : Vec m) := Flat.loss D.flat p.2 (z,p.1.2)
  have f : ContDiff ℝ ∞ (fun z : State m q × Vec m => (z.2,z.1.1.2)) :=
    contDiff_snd.prodMk contDiff_fst.fst.snd
  have sm : ContDiff ℝ ∞ (Function.uncurry g) :=
    (D.flat.smoothG.comp f).add (contDiff_fst.snd.mul (D.flat.smoothH.comp f))
  have grad := ContDiff.fderiv (m:=∞) (n:=∞) (f:=g) (g:=fun p => p.1.1) sm contDiff_fst.fst (by simp)
  have gi := ContinuousLinearMap.isInvertible_equiv (f:=D.metric.gram y)
  have inv := (gi.contDiffAt_map_inverse (𝕜:=ℝ) (n:=∞)).comp y
    (D.metric.smooth.contDiffAt (D.flat.isOpen.mem_nhds hy))
  let I := (InnerProductSpace.toDual ℝ (Vec m)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hg : ContDiffAt ℝ ∞ (fun u => (D.metric.gram u).symm.toContinuousLinearMap) y := by
    convert inv using 1
    funext z
    exact (ContinuousLinearMap.inverse_equiv _).symm
  have cmp := (hg.comp c contDiffAt_fst.fst).clm_apply ((I.contDiff.comp grad).contDiffAt (x:=c))
  apply cmp.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro p
  simp only [baseGrad,Robust.metricGrad,Flat.grad_riesz,I,g,Function.comp_apply,
    ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv]

/-- Smoothness holds locally near any zero normal point and zero tilt, where
the physical image and post-normal Euler base point lie in the tube. -/
theorem remainder_smooth_zero (D : Data m q d) {y : Vec m} (hy : y ∈ D.flat.openSet) :
    ContDiffAt ℝ ∞ (fun p : State m q => remainder D p.2 p.1) ((y,0),0) := by
  let c : State m q := ((y,0),0)
  let Z (p : State m q) : Pt m q := (p.1.1,post D p.2 p.1)
  have yz := source_zero D hy
  have hp := smooth_forces D yz 0
  have sz : ContDiffAt ℝ ∞ Z c := (contDiffAt_fst.fst).prodMk hp.2
  have zc : Z c = (y,0) := by simp [Z,c,post,fiberForce,(D.flat.flat y hy).2]
  have zsrc : Z c ∈ D.chart.source := zc.symm ▸ yz
  have cad := (chart_smooth D zsrc).comp c sz
  have force := cad.add hp.1
  have iz : impulse D 0 (y,0) = 0 := by
    simp [impulse,fiberForce,ambientForce,(D.flat.flat y hy).2,grad_zero D hy]
  have cz : D.chart (Z c) + impulse D c.2 c.1 = D.chart (y,0) := by
    rw [zc,show impulse D c.2 c.1=0 from iz,add_zero]
  have inv := D.inverse_smooth.contDiffAt (D.chart.open_target.mem_nhds (D.chart.map_source yz))
  have step := (cz.symm ▸ inv).comp c force
  have ref : ContDiffAt ℝ ∞ (fun p : State m q => (p.1.1-baseGrad D p.2 p.1,post D p.2 p.1)) c :=
    (contDiffAt_fst.fst.sub (base_grad_smooth D hy)).prodMk hp.2
  apply (step.sub ref).congr_of_eventuallyEq
  have n₀ : ∀ᶠ p : State m q in 𝓝 c, p.1 ∈ D.chart.source :=
    continuous_fst.continuousAt (D.chart.open_source.mem_nhds yz)
  have n₁ : ∀ᶠ p : State m q in 𝓝 c, Z p ∈ D.chart.source :=
    sz.continuousAt (D.chart.open_source.mem_nhds zsrc)
  filter_upwards [n₀,n₁] with p h₀ h₁
  simp only [remainder,reference_components, physical_split D h₀ p.2 h₁]
  rfl

#print axioms remainder_smooth_zero
end EoS.R5.FermiCore

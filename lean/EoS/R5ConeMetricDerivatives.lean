module
public import EoS.R5RobustSharpStep
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Differentiate the metric pairing in base coordinates. The derivatives
of the inverse Gram matrix appear once, with a minus sign. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric
open Flat (Vec)
open Robust (Metric metricGrad pairing)
open Set Filter
open scoped ContDiff Topology
variable {m : ℕ} {U : Set (Vec m)}

def metricJet (G : Metric m U) (y w u v : Vec m) :=
  inner ℝ u (fderiv ℝ (fun z => G.gram z v) y w)

def second (f : Vec m → ℝ) (y w u : Vec m) := fderiv ℝ (fderiv ℝ f) y w u

private theorem fixed_apply {f : Vec m → (Vec m →L[ℝ] ℝ)} {y : Vec m}
    (hf : DifferentiableAt ℝ f y) (u w : Vec m) :
    fderiv ℝ (fun z => f z u) y w = fderiv ℝ f y w u := by
  have H := (hf.hasFDerivAt.clm_apply (hasFDerivAt_const u y)).fderiv
  simp [H]

theorem second_eq (f : Vec m → ℝ) {y : Vec m} (sm : ContDiffAt ℝ ∞ f y) (w u : Vec m) :
    second f y w u = Flat.hess f y u w :=
  (fixed_apply ((sm.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).differentiableAt (by simp)) u w).symm

theorem grad_pair (G : Metric m U) {y : Vec m} (hy : y∈U) (f : Vec m → ℝ) (u : Vec m) :
    fderiv ℝ f y u = pairing G y (metricGrad G f y) u := by
  rw [← Flat.grad_pairing,pairing,G.symm y hy]
  simp [metricGrad]

theorem smooth_grad (G : Metric m U) (op : IsOpen U) {y : Vec m} (hy : y∈U)
    {f : Vec m → ℝ} (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (metricGrad G f) y := by
  have gr := (G.smooth y hy).contDiffAt (op.mem_nhds hy)
  have inv := ContinuousLinearMap.isInvertible_equiv (f:=G.gram y)
  have ordinary : ContDiffAt ℝ ∞ (Flat.grad f) y := by
    rw [show Flat.grad f = (InnerProductSpace.toDual ℝ _).symm ∘ fderiv ℝ f from funext (Flat.grad_riesz f)]
    exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
      (hf.fderiv_right (by simp))
  have inverse : (fun z => (G.gram z).symm.toContinuousLinearMap) =
      fun z => (G.gram z).toContinuousLinearMap.inverse :=
    funext (fun z => (ContinuousLinearMap.inverse_equiv _).symm)
  change ContDiffAt ℝ ∞ (fun z => (G.gram z).symm.toContinuousLinearMap (Flat.grad f z)) y
  have hi : ContDiffAt ℝ ∞ (fun z => (G.gram z).symm.toContinuousLinearMap) y := by
    rw [inverse]
    exact (inv.contDiffAt_map_inverse (𝕜:=ℝ) (n:=∞)).comp y gr
  exact hi.clm_apply ordinary

theorem gram_smooth (G : Metric m U) (op : IsOpen U) {y : Vec m} (hy : y∈U) (u : Vec m) :
    ContDiffAt ℝ ∞ (fun z => G.gram z u) y :=
  ((G.smooth y hy).contDiffAt (op.mem_nhds hy)).clm_apply contDiffAt_const

theorem metricJet_apply (G : Metric m U) (op : IsOpen U) {y : Vec m} (hy : y∈U)
    (w u v : Vec m) :
    metricJet G y w u v =
      inner ℝ u ((fderiv ℝ (fun z => (G.gram z).toContinuousLinearMap) y w) v) := by
  have sm := ((G.smooth y hy).contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
  have H := (sm.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).fderiv
  unfold metricJet
  change inner ℝ u (fderiv ℝ (fun z => (G.gram z).toContinuousLinearMap v) y w) = _
  simpa only [add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply] using
    congrArg (fun T : Vec m →L[ℝ] Vec m => inner ℝ u (T w)) H

theorem pairing_fixed_deriv (G : Metric m U) (op : IsOpen U) {y : Vec m}
    (hy : y∈U) (w u v : Vec m) :
    fderiv ℝ (fun z => pairing G z u v) y w = metricJet G y w u v := by
  dsimp only [pairing,metricJet]
  rw [fderiv_inner_apply ℝ (differentiableAt_const u) ((gram_smooth G op hy v).differentiableAt (by simp))]
  simp

/-- Differentiate the Riesz equation against a fixed test vector. -/
theorem derivative_grad (G : Metric m U) (op : IsOpen U) {y : Vec m} (hy : y∈U)
    {h : Vec m → ℝ} (sh : ContDiffAt ℝ ∞ h y) (w u : Vec m) :
    pairing G y (fderiv ℝ (metricGrad G h) y w) u =
      second h y w u - metricJet G y w (metricGrad G h y) u := by
  have eqn : (fun z => fderiv ℝ h z u) =ᶠ[𝓝 y] fun z => pairing G z (metricGrad G h z) u := by
    filter_upwards [op.mem_nhds hy] with z hz using grad_pair G hz h u
  have eqD := congrArg (fun L : Vec m →L[ℝ] ℝ => L w) (eqn.fderiv_eq (𝕜:=ℝ))
  change fderiv ℝ (fun z => fderiv ℝ h z u) y w =
    fderiv ℝ (fun z => inner ℝ (metricGrad G h z) (G.gram z u)) y w at eqD
  rw [fixed_apply ((sh.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).differentiableAt (by simp)),
    fderiv_inner_apply ℝ ((smooth_grad G op hy sh).differentiableAt (by simp))
      ((gram_smooth G op hy u).differentiableAt (by simp))] at eqD
  dsimp only [pairing,second,metricJet]
  linarith

def gradPair (G : Metric m U) (f h : Vec m → ℝ) (y : Vec m) :=
  pairing G y (metricGrad G f y) (metricGrad G h y)

theorem gradPair_deriv (G : Metric m U) (op : IsOpen U) {y : Vec m} (hy : y∈U)
    {f h : Vec m → ℝ} (sf : ContDiffAt ℝ ∞ f y) (sh : ContDiffAt ℝ ∞ h y) (w : Vec m) :
    fderiv ℝ (gradPair G f h) y w = second f y w (metricGrad G h y) +
      second h y w (metricGrad G f y) - metricJet G y w (metricGrad G h y) (metricGrad G f y) := by
  let k := metricGrad G h
  let g := metricGrad G f
  have eqn : gradPair G f h =ᶠ[𝓝 y] fun z => fderiv ℝ f z (k z) := by
    filter_upwards [op.mem_nhds hy] with z hz using (grad_pair G hz f _).symm
  have df := (sf.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).differentiableAt (by simp)
  have dk := (smooth_grad G op hy sh).differentiableAt (by simp)
  have H := (df.hasFDerivAt.clm_apply dk.hasFDerivAt).fderiv
  have comm (a b : Vec m) : pairing G y a b = pairing G y b a := by
    rw [pairing,G.symm y hy,real_inner_comm]; rfl
  rw [eqn.fderiv_eq]
  change fderiv ℝ (fun z => fderiv ℝ f z (metricGrad G h z)) y w = _
  rw [H]
  change fderiv ℝ f y (fderiv ℝ k y w) + second f y w (k y) = _
  rw [grad_pair G hy f,comm,derivative_grad G op hy sh]
  ring

theorem christoffel_test (G : Metric m U) (op : IsOpen U) {y : Vec m} (hy : y∈U)
    (f : Vec m → ℝ) (n : Vec m) :
    fderiv ℝ f y (Robust.christoffelDiag G y n) =
      metricJet G y n (metricGrad G f y) n - metricJet G y (metricGrad G f y) n n / 2 := by
  rw [grad_pair G hy f]
  simp only [pairing,Robust.christoffelDiag,ContinuousLinearEquiv.apply_symm_apply,
    inner_sub_right,real_inner_smul_right]
  have fld : inner ℝ (metricGrad G f y) (Flat.grad (fun z => pairing G z n n) y) =
      metricJet G y (metricGrad G f y) n n :=
    (real_inner_comm _ _).symm.trans ((Flat.grad_pairing _ _ _).trans (pairing_fixed_deriv G op hy ..))
  unfold pairing at fld
  rw [fld]
  unfold metricJet
  ring

#print axioms gradPair_deriv
#print axioms christoffel_test
end EoS.R5.ConeMetric

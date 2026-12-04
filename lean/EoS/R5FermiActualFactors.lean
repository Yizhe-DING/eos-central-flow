module
public import EoS.R5FermiFactorAlgebra
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! R5-04. Target: factor the three projections of the actual remainder along
a signed adapted ray. Progress: assembling the joint smooth coefficient
functions. Next: use the exact projected inverse Taylor identities. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Fermi.Weighted Set Filter
open scoped ContDiff Topology
variable {m q d : ℕ}

private theorem smooth_adjoint {j k : ℕ} {a : Signed m q}
    {L : Signed m q → Vec j →L[ℝ] Vec k}
    (hL : ContDiffAt ℝ ∞ L a) :
    ContDiffAt ℝ ∞ (fun p => (L p).adjoint) a := by
  let op : (Vec j →L[ℝ] Vec k) →L[ℝ] Vec k →L[ℝ] Vec j :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact op.contDiff.contDiffAt.comp a hL

private theorem inverse_gram_reg (D : Data m q d) {y : Vec m} (hy : y ∈ D.flat.openSet) :
    ContDiffAt ℝ ∞ (fun u => (D.metric.gram u).symm.toContinuousLinearMap) y := by
  have inv := ContinuousLinearMap.isInvertible_equiv (f:=D.metric.gram y)
  have eqn : (fun u => (D.metric.gram u).symm.toContinuousLinearMap) =
      fun u => (D.metric.gram u).toContinuousLinearMap.inverse :=
    funext (fun u => (ContinuousLinearMap.inverse_equiv _).symm)
  rw [eqn]
  exact (inv.contDiffAt_map_inverse (𝕜:=ℝ) (n:=∞)).comp y
    (D.metric.smooth.contDiffAt (D.flat.isOpen.mem_nhds hy))

/-- The inverse linearization coefficients depend smoothly on all scaled
parameters, including a general (possibly non-stable) second-order input. -/
theorem coefficients_smooth (D : Data m q d) (a : Param m q) (ha : a.1∈D.flat.openSet)
    {u : Signed m q → Vec m} {W : Signed m q → Vec (q+1)} {F : Signed m q → Vec d}
    (hu : ContDiffAt ℝ ∞ u (0,a)) (hW : ContDiffAt ℝ ∞ W (0,a))
    (hF : ContDiffAt ℝ ∞ F (0,a)) :
    let x := fun p : Signed m q => p.2.2.2.1
    let s := fun p : Signed m q => D.flat.s p.2.1
    let β := fun p => x p*(1-s p)
    let α := fun p => x p*s p
    ContDiffAt ℝ ∞ (fun p => baseCoeff D p.2.1 (u p) (axis q) p.2.2.2.2 (W p) (F p)
      p.1 (x p) (α p) (β p)) (0,a) ∧
    ContDiffAt ℝ ∞ (fun p => normalCoeff D p.2.1 (u p) (axis q) (W p) p.1 (β p)) (0,a) ∧
    ContDiffAt ℝ ∞ (fun p => criticalCoeff D p.2.1 (u p) (axis q) (W p)) (0,a) := by
  dsimp only
  let c : Signed m q := (0,a)
  have reg := D.flat.isOpen.mem_nhds ha
  have y : ContDiffAt ℝ ∞ (fun p : Signed m q => p.2.1) c := contDiffAt_snd.fst
  have n := (D.frame_smooth.contDiffAt reg).comp c y
  have dn := ((D.frame_smooth.contDiffAt reg).fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).comp c y
  have dg := ((D.gamma_smooth.contDiffAt reg).fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).comp c y
  have gs := ((D.flat.smoothS.contDiffAt reg).comp c y)
  have w : ContDiffAt ℝ ∞ (fun p : Signed m q => p.2.2.2.2) c := contDiffAt_snd.snd.snd.snd
  have x : ContDiffAt ℝ ∞ (fun p : Signed m q => p.2.2.2.1) c := contDiffAt_snd.snd.snd.fst
  have v : ContDiffAt ℝ ∞ (fun _ : Signed m q => axis q) c := contDiffAt_const
  have flip {w' : Signed m q → Vec (q+1)} (hw : ContDiffAt ℝ ∞ w' c) :
      ContDiffAt ℝ ∞ (fun p => (frameD D p.2.1).flip (w' p)) c := by
    let eval : Vec (q+1) →L[ℝ] (Vec (q+1) →L[ℝ] Vec d) →L[ℝ] Vec d :=
      ContinuousLinearMap.apply ℝ (Vec d)
    have map := (eval.contDiff.contDiffAt.comp c hw).clm_comp dn
    apply map.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun _ => by ext; rfl)
  have t : ContDiffAt ℝ ∞ (fun p : Signed m q => p.1) c := contDiffAt_fst
  have β := x.mul ((contDiffAt_const (c:=1)).sub gs)
  have α := x.mul gs
  have h := (dn.clm_apply hu).clm_apply ((β.smul v).add (t.smul hW))
  have g := (inverse_gram_reg D ha).comp c y
  have nv := n.clm_apply v
  refine ⟨?_,?_,?_⟩
  · exact g.clm_apply (((((smooth_adjoint dg).clm_apply h).neg.add
      (α.smul ((smooth_adjoint (flip w)).clm_apply nv))).add
      (x.smul ((smooth_adjoint (flip v)).clm_apply hF))).add
      (t.smul ((smooth_adjoint (flip w)).clm_apply hF)))
  · exact ((smooth_adjoint n).clm_apply h).neg
  · exact (((dn.clm_apply hu).clm_apply hW).inner ℝ nv).neg

/-- Actual adapted Fermi remainders along a signed weighted ray have smooth
local quotients even where the signed radius vanishes. -/
theorem actual_factors (D : Data m q d) (adapted : Adapted D) (a : Param m q)
    (ha : a.1∈D.flat.openSet) :
    ∃ (T : Signed m q → Vec m) (W : Signed m q → Vec (q+1)) (Z : Signed m q → ℝ),
      ContDiffAt ℝ ∞ T (0,a) ∧ ContDiffAt ℝ ∞ W (0,a) ∧ ContDiffAt ℝ ∞ Z (0,a) ∧
      ∀ᶠ p in 𝓝 ((0:ℝ),a),
        let R := remainder D (canonical p).2 (canonical p).1
        R.1 = p.1^3 • T p ∧ R.2 = p.1^3 • W p ∧ inner ℝ (axis q) R.2 = p.1^4 * Z p := by
  obtain ⟨T,W,F,hT,hW,hF,forces⟩ := divided_forces D adapted a ha
  let c : Signed m q := (0,a)
  let A (p : Signed m q) := fderiv ℝ D.chart.symm (D.chart (shifted D p)) (T p)
  obtain ⟨Q,hQ,hA,expansion⟩ := inverse_taylor_lift D a ha hT (forces.mono (fun _ hp => hp.1))
  let x (p : Signed m q) := p.2.2.2.1
  let α (p : Signed m q) := x p * D.flat.s p.2.1
  let β (p : Signed m q) := x p * (1-D.flat.s p.2.1)
  let b (p : Signed m q) := baseCoeff D p.2.1 (A p).1 (axis q) p.2.2.2.2 (W p) (F p)
    p.1 (x p) (α p) (β p)
  let n (p : Signed m q) := normalCoeff D p.2.1 (A p).1 (axis q) (W p) p.1 (β p)
  let z (p : Signed m q) := criticalCoeff D p.2.1 (A p).1 (axis q) (W p)
  have hc := coefficients_smooth D a ha hA.fst hW hF
  change ContDiffAt ℝ ∞ b c ∧ ContDiffAt ℝ ∞ n c ∧ ContDiffAt ℝ ∞ z c at hc
  have t : ContDiffAt ℝ ∞ (fun p : Signed m q => p.1) c := contDiffAt_fst
  refine ⟨fun p => b p + p.1 • (Q p).1,fun p => n p + p.1 • (Q p).2,
    fun p => z p + inner ℝ (axis q) (Q p).2,hc.1.add (t.smul hQ.fst),hc.2.1.add (t.smul hQ.snd),
    hc.2.2.add (contDiffAt_const.inner ℝ hQ.snd),?_⟩
  filter_upwards [forces,expansion] with p hf he
  obtain ⟨imp,postE,amb⟩ := hf
  obtain ⟨source,postSource,raw⟩ := he
  have bE := base_coefficient_eq D source (canonical p).2 postSource (axis q) p.2.2.2.2
    (W p) (F p) (T p) p.1 (x p) (α p) (β p) rfl postE amb imp
  obtain ⟨nE,zE⟩ := normal_coefficients_eq D source (canonical p).2 postSource (axis q) (W p)
    (T p) p.1 (β p) postE imp
  change p.1^2 • (A p).1 + _ = p.1^3 • b p at bE
  change p.1^2 • (A p).2 = p.1^3 • n p at nE
  change inner ℝ (axis q) (p.1^2 • (A p).2) = p.1^4 * z p at zE
  dsimp only
  rw [raw]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  change (_+p.1^4 • (Q p).1 = p.1^3 • (b p + p.1 • (Q p).1)) ∧
    (p.1^2 • (A p).2 + p.1^4 • (Q p).2 = p.1^3 • (n p + p.1 • (Q p).2)) ∧
    inner ℝ (axis q) (p.1^2 • (A p).2 + p.1^4 • (Q p).2) =
      p.1^4 * (z p + inner ℝ (axis q) (Q p).2)
  rw [inner_add_right,zE,real_inner_smul_right,bE,nE,smul_add,smul_add,smul_smul,smul_smul,
    ← pow_succ, mul_add]
  exact ⟨rfl,rfl,rfl⟩

#print axioms coefficients_smooth
#print axioms actual_factors
end EoS.R5.FermiCore

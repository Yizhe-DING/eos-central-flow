module
public import EoS.R5FermiForce

/-! R5-04. Joint smooth Hadamard division of the physical tangential impulse
and the post-normal Euler fiber, uniformly in the signed ray's parameters
near every adapted Fermi base point. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Fermi.Weighted
open Flat.Division Filter Set
open scoped ContDiff Topology
variable {m q d : ℕ}

theorem germ_taylor_two {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {a : P}
    {f : ℝ × P → Z} (hf : ContDiffAt ℝ ∞ f (0,a)) :
    ContDiffAt ℝ ∞ (Flat.Division.remainder f 2) (0,a) ∧
    ∀ᶠ p in 𝓝 ((0:ℝ),a), f p = f (0,p.2) + p.1 • quotient f (0,p.2) + p.1^2 • Flat.Division.remainder f 2 p := by
  have sm := quotient_smoothAt hf
  refine ⟨quotient_smoothAt sm,?_⟩
  filter_upwards [factor_eventually hf,factor_eventually sm] with p hp hq
  have eq := sub_eq_iff_eq_add.mp hp
  have eq' := sub_eq_iff_eq_add.mp hq
  change f p = _+_+p.1^2 • quotient (quotient f) p
  rw [eq,eq',smul_add,smul_smul,pow_two]
  abel

theorem quotient_line {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {a : P}
    {f : ℝ × P → Z} (hf : ContDiffAt ℝ ∞ f (0,a)) :
    HasDerivAt (fun t => f (t,a)) (quotient f (0,a)) 0 := by
  have h := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ => (t,a)) 0
    ((hasDerivAt_id 0).prodMk (hasDerivAt_const (0:ℝ) a))
  rwa [quotient_zero]

abbrev axis (q : ℕ) : Vec (q+1) := EuclideanSpace.single (0:Fin (q+1)) 1

def impulseLift (D : Data m q d) (p : ℝ × Param m q) :=
  let z := ray (axis q) p
  impulse D z.2 z.1

def postLift (D : Data m q d) (p : ℝ × Param m q) :=
  let z := ray (axis q) p
  post D z.2 z.1

def ambientLift (D : Data m q d) (p : ℝ × Param m q) :=
  let z := ray (axis q) p
  ambientForce D z.2 z.1

theorem smooth_lifts (D : Data m q d) (a : Param m q) (ha : a.1∈D.flat.openSet) :
    ContDiffAt ℝ ∞ (impulseLift D) (0,a) ∧ ContDiffAt ℝ ∞ (postLift D) (0,a) ∧
    ContDiffAt ℝ ∞ (ambientLift D) (0,a) := by
  have hp := source_zero D ha
  have hz : ray (axis q) (0,a) = ((a.1,0),0) := by simp [ray]
  have sm := smooth_forces D hp 0
  have s₁ := (hz.symm ▸ sm.1).comp (0,a) (ray_smooth _).contDiffAt
  have s₂ := (hz.symm ▸ sm.2).comp (0,a) (ray_smooth _).contDiffAt
  have tz := D.chart.open_target.mem_nhds (D.chart.map_source hp)
  let z (p : ℝ × Param m q) := D.chart (ray (axis q) p).1
  have cd : ContDiffAt ℝ ∞ D.chart (ray (axis q) (0,a)).1 := by rw [hz]; exact chart_smooth D hp
  have cr := cd.comp (0,a) ((ray_smooth (axis q)).fst.contDiffAt)
  have diffGrad {f : Vec d → ℝ} (hf : ContDiffOn ℝ ∞ f D.chart.target) :
      ContDiffAt ℝ ∞ (Flat.grad f) (D.chart (a.1,0)) := by
    let I := (InnerProductSpace.toDual ℝ (Vec d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    rw [show Flat.grad f = I ∘ fderiv ℝ f from funext (Flat.grad_riesz f)]
    exact I.contDiff.contDiffAt.comp _ ((hf.contDiffAt tz).fderiv_right (by simp))
  have atz : z (0,a) = D.chart (a.1,0) := by simp [z,hz]
  have sa := ((atz.symm ▸ diffGrad D.g_smooth).comp (0,a) cr).add
    (((ray_smooth (axis q)).snd.contDiffAt).smul ((atz.symm ▸ diffGrad D.h_smooth).comp (0,a) cr))
  exact ⟨s₁,s₂,sa⟩

/-- All three expansions use smooth functions of the same (signed radius,
base, tilt, critical seed, stable vector). No iterative orbit law enters. -/
theorem divided_forces (D : Data m q d) (adapted : Adapted D) (a : Param m q) (ha : a.1∈D.flat.openSet) :
    ∃ (T : ℝ × Param m q → Vec d) (W : ℝ × Param m q → Vec (q+1)) (F : ℝ × Param m q → Vec d),
    ContDiffAt ℝ ∞ T (0,a) ∧ ContDiffAt ℝ ∞ W (0,a) ∧ ContDiffAt ℝ ∞ F (0,a) ∧
    ∀ᶠ p in 𝓝 ((0:ℝ),a),
      impulseLift D p = p.1^2 • T p ∧
      postLift D p = (p.1*(p.2.2.2.1*(1-D.flat.s p.2.1))) • axis q + p.1^2 • W p ∧
      ambientLift D p = (p.1*(p.2.2.2.1*D.flat.s p.2.1)) • D.frame p.2.1 (axis q) + p.1^2 • F p := by
  obtain ⟨st,sw,sf⟩ := smooth_lifts D a ha
  obtain ⟨ct,et⟩ := germ_taylor_two st
  obtain ⟨cw,ew⟩ := germ_taylor_two sw
  obtain ⟨cf,ef⟩ := germ_taylor_two sf
  refine ⟨_,_,_,ct,cw,cf,?_⟩
  have near : ∀ᶠ p : ℝ × Param m q in 𝓝 (0,a), p.2.1∈D.flat.openSet :=
    continuous_snd.fst.continuousAt (D.flat.isOpen.mem_nhds ha)
  filter_upwards [near,et,ew,ef] with p hp ht hw hF
  let b := p.2
  obtain ⟨sT,sW,sF⟩ := smooth_lifts D b hp
  have hj := force_ray_jets D hp b.2.1 b.2.2.1 b.2.2.2
  dsimp only at hj
  rw [adapted b.1 hp] at hj
  obtain ⟨t0,w0,t1,w1,f1⟩ := hj
  have tz : impulseLift D (0,b) = 0 := by simpa [impulseLift,ray,fiberRay,b] using t0
  have wz : postLift D (0,b) = 0 := by simpa [postLift,ray,fiberRay,b] using w0
  change HasDerivAt (fun t => impulseLift D (t,b)) 0 0 at t1
  change HasDerivAt (fun t => postLift D (t,b)) _ 0 at w1
  change HasDerivAt (fun t => ambientLift D (t,b)) _ 0 at f1
  have f0 : ambientLift D (0,b) = 0 := by
    simpa [ambientLift,ray,ambientForce] using grad_zero D (y:=b.1) hp
  have tjet := (quotient_line sT).unique t1
  have wjet := (quotient_line sW).unique w1
  have fjet := (quotient_line sF).unique f1
  change impulseLift D p = impulseLift D (0,b) + p.1 • quotient _ (0,b) + _ at ht
  change postLift D p = postLift D (0,b) + p.1 • quotient _ (0,b) + _ at hw
  change ambientLift D p = ambientLift D (0,b) + p.1 • quotient _ (0,b) + _ at hF
  rw [tz,tjet,smul_zero,zero_add,zero_add] at ht
  rw [wz,wjet,zero_add,smul_smul] at hw
  rw [f0,fjet,zero_add,map_smul,smul_smul] at hF
  exact ⟨ht,hw,hF⟩

#print axioms smooth_lifts
#print axioms divided_forces
end EoS.R5.FermiCore

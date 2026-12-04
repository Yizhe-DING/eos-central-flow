module
public import EoS.R5FermiWeightedJets
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! R5-04. A finite Taylor test for the repaired predicate in a chart with
a fixed top normal axis. The tests refer to the jets on the zero section of
the original remainder and of its first tangent-output derivatives. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Fermi.Weighted
open Flat (Vec Pt)
open Set Flat.Division
open scoped ContDiff
variable {m q : ℕ}

abbrev tangentIn : Vec m →L[ℝ] State m q :=
  (ContinuousLinearMap.inl ℝ (Pt m q) ℝ).comp
    (ContinuousLinearMap.inl ℝ (Vec m) (Vec (q+1)))
abbrev normalIn : Vec (q+1) →L[ℝ] State m q :=
  (ContinuousLinearMap.inl ℝ (Pt m q) ℝ).comp
    (ContinuousLinearMap.inr ℝ (Vec m) (Vec (q+1)))

def td (F : State m q → Vec m) (p : State m q) := (fderiv ℝ F p).comp tangentIn
def nd (F : State m q → Vec m) (p : State m q) := (fderiv ℝ F p).comp normalIn

/-- Only ordinary finite derivatives are tested. The stable derivative is
allowed weight one in t, and the critical derivative has weight two. -/
structure Jets (D : Flat.Data m q) (v : Vec (q+1)) (R : State m q → Pt m q) : Prop where
  tangent : Vanishes v D.openSet (fun p => (R p).1) 3
  base : Vanishes v D.openSet (td (fun p => (R p).1)) 3
  fiber : Vanishes v D.openSet (nd (fun p => (R p).1)) 1
  top : Vanishes v D.openSet (fun p => nd (fun p => (R p).1) p v) 2
  critical : Vanishes v D.openSet (fun p => inner ℝ v (R p).2) 4
  stable : Vanishes v D.openSet (fun p => (R p).2 - inner ℝ v (R p).2 • v) 3

theorem split_of_jets (D : Flat.Data m q) (v : Vec (q+1))
    (axis : ∀ y ∈ D.openSet, D.v y = v) (R : State m q → Pt m q)
    (smooth : ContDiff ℝ ∞ R) (jets : Jets D v R) :
    Cone.SplitAdmissible D (fun ε p => R (p,ε)) := by
  let T (p : State m q) := (R p).1
  have ht : ContDiff ℝ ∞ T := smooth.fst
  have hb : ContDiff ℝ ∞ (td T) := (ht.fderiv_right (by simp)).clm_comp contDiff_const
  have hn : ContDiff ℝ ∞ (nd T) := (ht.fderiv_right (by simp)).clm_comp contDiff_const
  have hc : ContDiff ℝ ∞ (fun p => inner ℝ v (R p).2) := contDiff_const.inner ℝ smooth.snd
  have hs : ContDiff ℝ ∞ (fun p => (R p).2-inner ℝ v (R p).2 • v) := smooth.snd.sub (hc.smul contDiff_const)
  intro K hK y₀ hy₀
  let V := D.openSet ∩ Metric.ball y₀ 1
  obtain ⟨A,hA,bA⟩ := uniform_radial ht jets.tangent y₀ K
  obtain ⟨B,hB,bB⟩ := uniform_parity ht jets.tangent y₀ K
  obtain ⟨F,hF,bF⟩ := uniform_radial hn jets.fiber y₀ K
  obtain ⟨J,hJ,bJ⟩ := uniform_radial (hn.clm_apply (contDiff_const (c:=v))) jets.top y₀ K
  obtain ⟨G,hG,bG⟩ := uniform_radial hb jets.base y₀ K
  obtain ⟨N,hN,bN⟩ := uniform_radial hc jets.critical y₀ K
  obtain ⟨S,hS,bS⟩ := uniform_radial hs jets.stable y₀ K
  let C := A+B+F+J+G+N+S
  have upper : A≤C ∧ B≤C ∧ F≤C ∧ J≤C ∧ G≤C ∧ N≤C ∧ S≤C := by
    dsimp [C]; refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  refine ⟨V,D.isOpen.inter Metric.isOpen_ball,⟨hy₀,Metric.mem_ball_self zero_lt_one⟩,
    inter_subset_left,1/2,C,by norm_num,by dsimp [C]; positivity,?_⟩
  intro y hy ξ ε cone
  have vy := axis y hy.1
  let t := Real.sqrt (Cone.scale D ε y ξ)
  obtain ⟨tp,t1,a,ha,ay,orig,flip⟩ := rescale D hK
    (Metric.ball_subset_closedBall hy.2) cone (D.unit y hy.1)
  change 0 ≤ t at tp
  have st : t^2 = Cone.scale D ε y ξ := Real.sq_sqrt (by unfold Cone.scale; linarith [sq_nonneg (inner ℝ (D.v y) ξ),cone.2.1])
  change ray (D.v y) (t,a) = _ at orig
  change ray (D.v y) (-t,a) = _ at flip
  rw [vy] at orig flip
  have ta : |t|≤1 := by rw [abs_of_nonneg tp]; exact t1
  have aU : a.1∈D.openSet := ay ▸ hy.1
  specialize bA t ta _ ha aU
  specialize bB t ta _ ha aU
  specialize bF t ta _ ha aU
  specialize bJ t ta _ ha aU
  specialize bG t ta _ ha aU
  specialize bN t ta _ ha aU
  specialize bS t ta _ ha aU
  simp only [orig,flip,abs_of_nonneg tp,pow_one] at bA bB bF bJ bG bN bS
  have cube (a : ℝ) : a*t^3 = a * Cone.scale D ε y ξ * t := by rw [←st]; ring
  have fourth (a : ℝ) : a*t^4 = a * (Cone.scale D ε y ξ)^2 := by rw [←st]; ring
  have bt : HasFDerivAt (fun z => T ((z,ξ),ε)) (td T ((y,ξ),ε)) y := by
    have hc := (ht.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y
      (((hasFDerivAt_id y).prodMk (hasFDerivAt_const ξ y)).prodMk (hasFDerivAt_const ε y))
    exact hc
  have nt : HasFDerivAt (fun z => T ((y,z),ε)) (nd T ((y,ξ),ε)) ξ := by
    have hc := (ht.differentiable (by simp)).differentiableAt.hasFDerivAt.comp ξ
      (((hasFDerivAt_const y ξ).prodMk (hasFDerivAt_id ξ)).prodMk (hasFDerivAt_const ε ξ))
    exact hc
  obtain ⟨ca,cb,cf,cj,cg,cn,cs⟩ := upper
  refine ⟨?_,?_,⟨_,nt.hasFDerivWithinAt,?_,?_⟩,⟨_,bt.hasFDerivWithinAt,?_⟩,?_,?_⟩
  · exact (bA.trans (mul_le_mul_of_nonneg_right ca (pow_nonneg tp 3))).trans_eq (cube C)
  · exact (bB.trans (mul_le_mul_of_nonneg_right cb (pow_nonneg tp 4))).trans_eq (fourth C)
  · rw [vy]
    exact (bJ.trans (mul_le_mul_of_nonneg_right cj (sq_nonneg _))).trans_eq (by rw [st])
  · intro z _
    exact ((nd T ((y,ξ),ε)).le_opNorm z).trans (mul_le_mul_of_nonneg_right
      (bF.trans (mul_le_mul_of_nonneg_right cf tp)) (norm_nonneg _))
  · exact (bG.trans (mul_le_mul_of_nonneg_right cg (pow_nonneg tp 3))).trans_eq (cube C)
  · rw [vy]
    exact (bN.trans (mul_le_mul_of_nonneg_right cn (pow_nonneg tp 4))).trans_eq (fourth C)
  · unfold Flat.perp; rw [vy]
    exact (bS.trans (mul_le_mul_of_nonneg_right cs (pow_nonneg tp 3))).trans_eq (cube C)

#print axioms split_of_jets
end EoS.R5.Fermi.Weighted

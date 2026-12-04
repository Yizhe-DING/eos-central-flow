module
public import EoS.R5FlatJetFamily
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Mixed
open scoped BigOperators ContDiff
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {j : ℕ}

private theorem slot_bijective (m : ℝ) (L : Fin j → X →L[ℝ] X)
    (gap : ∏ i, ‖L i‖ < |m|) (R : StableForm X j) :
    ∃! P : StableForm X j, m • P - P.compContinuousLinearMap L = R := by
  let A : StableForm X j →L[ℝ] StableForm X j := ContinuousMultilinearMap.compContinuousLinearMapL L
  have hA : ‖A‖ ≤ ∏ i, ‖L i‖ := ContinuousMultilinearMap.norm_compContinuousLinearMapL_le ℝ _
  have hp : 0 < |m| := (Finset.prod_nonneg (fun _ _ => norm_nonneg _)).trans_lt gap
  have hm := abs_pos.mp hp
  have small : ‖m⁻¹ • A‖ < 1 := by
    let c := ‖A‖ / |m|
    have hc : ‖m⁻¹ • A‖ ≤ c := by
      apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg A.opNorm_nonneg hp.le)
      intro x
      change ‖m⁻¹ • A x‖ ≤ c * ‖x‖
      rw [norm_smul,Real.norm_eq_abs,abs_inv]
      calc
        |m|⁻¹ * ‖A x‖ ≤ |m|⁻¹ * (‖A‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm _) (inv_nonneg.mpr hp.le)
        _ = c * ‖x‖ := by dsimp [c]; ring
    exact hc.trans_lt ((div_lt_iff₀ hp).mpr (by simpa using hA.trans_lt gap))
  have bij := ContinuousLinearMap.isUnit_iff_bijective.mp (isUnit_one_sub_of_norm_lt_one small)
  have unique := (Function.bijective_iff_existsUnique _).mp bij (m⁻¹ • R)
  have eqn (P : StableForm X j) :
      (1 - m⁻¹ • A) P = m⁻¹ • R ↔ m • P - P.compContinuousLinearMap L = R := by
    change P-m⁻¹ • A P=m⁻¹ • R ↔ m • P-A P=R
    constructor
    · intro h
      have hh := congrArg (fun z : StableForm X j => m • z) h
      simpa only [smul_sub,smul_smul,mul_inv_cancel₀ hm,one_smul] using hh
    · intro h
      have hh := congrArg (fun z : StableForm X j => m⁻¹ • z) h
      simpa only [smul_sub,smul_smul,inv_mul_cancel₀ hm,one_smul] using hh
  obtain ⟨P,hP,huniq⟩ := unique
  exact ⟨P,(eqn _).mp hP, fun p h => huniq _ ((eqn _).mpr h)⟩

def timePart : (ℝ × X) →L[ℝ] (ℝ × X) :=
  (ContinuousLinearMap.fst ℝ ℝ X).prod 0

def stablePart (S : X →L[ℝ] X) : (ℝ × X) →L[ℝ] (ℝ × X) :=
  (0 : (ℝ × X) →L[ℝ] ℝ).prod (S.comp (ContinuousLinearMap.snd ℝ ℝ X))

def chooseSlot (J : Finset (Fin j)) (S : X →L[ℝ] X) (i : Fin j) :=
  if i ∈ J then stablePart S else timePart

def block (S : X →L[ℝ] X) := timePart + stablePart S

private theorem slot_gap (J : Finset (Fin j)) (hJ : J.Nonempty)
    (S : X →L[ℝ] X) (hS : ‖S‖ ≤ 1) :
    ∏ i, ‖chooseSlot J S i‖ ≤ ‖S‖ := by
  have ht : ‖(timePart : (ℝ × X) →L[ℝ] _)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(x.1,(0:X))‖ ≤ 1 * ‖x‖
    simp [Prod.norm_def]
  have hs : ‖stablePart S‖ ≤ ‖S‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ S.opNorm_nonneg
    intro x
    change ‖((0:ℝ),S x.2)‖ ≤ ‖S‖ * ‖x‖
    simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) S.opNorm_nonneg)
  obtain ⟨i,hi⟩ := hJ
  have rest : ∏ k ∈ Finset.univ.erase i, ‖chooseSlot J S k‖ ≤ 1 := by
    calc
      _ ≤ ∏ _k ∈ Finset.univ.erase i, (1:ℝ) := by
        apply Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
        intro k hk
        unfold chooseSlot
        split <;> first | exact hs.trans hS | exact ht
      _ = 1 := by simp
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  apply (mul_le_of_le_one_right (norm_nonneg _) rest).trans
  simpa [chooseSlot,hi] using hs

private def projected (J : Finset (Fin j)) (P : StableForm (ℝ × X) j) :=
  P.compContinuousLinearMap (chooseSlot J (ContinuousLinearMap.id ℝ X))

private theorem sum_projected (P : StableForm (ℝ × X) j) (v : Fin j → ℝ × X) :
    ∑ J : Finset (Fin j), projected J P v = P v := by
  let w := fun i => ((0:ℝ),(v i).2)
  let t := fun i => ((v i).1,(0:X))
  have e : w+t = v := by funext i; simp [w,t]
  have sum := P.toMultilinearMap.map_add_univ w t
  rw [e] at sum
  change ∑ J, projected J P v = P.toMultilinearMap v
  rw [sum]
  apply Finset.sum_congr rfl
  intro J _
  apply congrArg P
  funext i
  by_cases hi : i ∈ J <;> simp [Finset.piecewise,chooseSlot,hi,w,t,timePart,stablePart]

private theorem compress (J : Finset (Fin j)) (S : X →L[ℝ] X) (i : Fin j)
    (v : ℝ × X) :
    chooseSlot J (ContinuousLinearMap.id ℝ X) i (block S v) = chooseSlot J S i v ∧
    chooseSlot J S i (chooseSlot J (ContinuousLinearMap.id ℝ X) i v) = chooseSlot J S i v ∧
    chooseSlot J (ContinuousLinearMap.id ℝ X) i (chooseSlot J S i v) = chooseSlot J S i v := by
  by_cases hi : i ∈ J <;> simp [chooseSlot,hi,timePart,stablePart,block]

private theorem component_solution (m : ℝ) (S : X →L[ℝ] X) (hS : ‖S‖ ≤ 1) (hm : m ≠ 1)
    (gap : ‖S‖ < |m|) (R : StableForm (ℝ × X) j) (J : Finset (Fin j)) :
    ∃ P : StableForm (ℝ × X) j, ∀ v, m * P v - P (fun i => block S (v i)) = projected J R v := by
  by_cases empty : J = ∅
  · subst J
    refine ⟨(m-1)⁻¹ • projected ∅ R,?_⟩
    intro v
    have same : projected ∅ R (fun i => block S (v i)) = projected ∅ R v := by
      apply congrArg R
      funext i
      simp [chooseSlot,block,timePart,stablePart]
    change m*((m-1)⁻¹ * projected ∅ R v) - (m-1)⁻¹ * projected ∅ R _ = _
    rw [same]
    field_simp [sub_ne_zero.mpr hm]
  · obtain ⟨P,eqn,_⟩ := slot_bijective m (chooseSlot J S)
      ((slot_gap J (Finset.ne_empty_iff_nonempty.mp empty) S hS).trans_lt gap) R
    refine ⟨projected J P,?_⟩
    intro v
    let u := fun i => chooseSlot J (ContinuousLinearMap.id ℝ X) i (v i)
    have at_u := congrArg (fun Q : StableForm (ℝ × X) j => Q u) eqn
    change m * P u - P (fun i => chooseSlot J S i (u i)) = R u at at_u
    change m * P u - P (fun i => chooseSlot J (ContinuousLinearMap.id ℝ X) i (block S (v i))) = R u
    convert at_u using 2
    exact congrArg P (funext fun i => ((compress J S i (v i)).1).trans
      ((compress J S i (v i)).2.1).symm)

private theorem trivial_kernel (m : ℝ) (S : X →L[ℝ] X) (hS : ‖S‖ ≤ 1) (hm : m ≠ 1)
    (gap : ‖S‖ < |m|) (P : StableForm (ℝ × X) j)
    (ker : ∀ v, m * P v = P (fun i => block S (v i))) : P = 0 := by
  ext v
  rw [← sum_projected P v]
  apply Finset.sum_eq_zero
  intro J _
  let U := chooseSlot J (ContinuousLinearMap.id ℝ X)
  let A := chooseSlot J S
  by_cases empty : J = ∅
  · subst J
    have same : (fun i => block S (U i (v i))) = (fun i => U i (v i)) := by
      funext i
      simp [U,chooseSlot,block,timePart,stablePart]
    have eqn := ker (fun i => U i (v i))
    rw [same] at eqn
    change P (fun i => U i (v i)) = 0
    exact (mul_eq_zero.mp (show (m-1)*P (fun i => U i (v i))=0 by linarith only [eqn])).resolve_left
      (sub_ne_zero.mpr hm)
  · have eqn : m • projected J P - (projected J P).compContinuousLinearMap A = 0 := by
      ext z
      have step := ker (fun i => U i (z i))
      change m * P (fun i => U i (z i)) - P (fun i => U i (A i (z i))) = 0
      rw [step,sub_eq_zero]
      apply congrArg P
      funext i
      by_cases hi : i ∈ J <;> simp [U,A,chooseSlot,hi,block,timePart,stablePart]
    have uniq := slot_bijective m A ((slot_gap J (Finset.ne_empty_iff_nonempty.mp empty) S hS).trans_lt gap)
      (0 : StableForm (ℝ × X) j)
    have zsol : m • (0 : StableForm (ℝ × X) j) - (0 : StableForm (ℝ × X) j).compContinuousLinearMap A = 0 := by
      ext z
      change m * 0 - 0 = (0:ℝ)
      ring
    rw [uniq.unique eqn zsol]
    rfl

/-- The neutral ε-coordinate and all stable variables are included in the
same Taylor form, without any symmetry or orientability hypothesis on that form. -/
theorem parameter_stable_unique (m : ℝ) (S : X →L[ℝ] X) (hS : ‖S‖ ≤ 1)
    (hm : m ≠ 1) (gap : ‖S‖ < |m|) (R : StableForm (ℝ × X) j) :
    ∃! P : StableForm (ℝ × X) j, m • P -
      P.compContinuousLinearMap (fun _ => block S) = R := by
  classical
  choose sol hsol using component_solution m S hS hm gap R
  let P := ∑ J : Finset (Fin j), sol J
  have eqn : m • P - P.compContinuousLinearMap (fun _ => block S) = R := by
    ext v
    change m * (∑ J, sol J) v - (∑ J, sol J) (fun i => block S (v i)) = R v
    rw [sum_apply,sum_apply,
      Finset.mul_sum,← Finset.sum_sub_distrib,← sum_projected R v]
    exact Finset.sum_congr rfl fun J _ => hsol J v
  refine ⟨P,eqn,?_⟩
  intro Q hQ
  apply sub_eq_zero.mp
  apply trivial_kernel m S hS hm gap
  intro v
  have q := congrArg (fun Z : StableForm (ℝ × X) j => Z v) hQ
  have p := congrArg (fun Z : StableForm (ℝ × X) j => Z v) eqn
  change m * Q v - Q (fun i => block S (v i)) = R v at q
  change m * P v - P (fun i => block S (v i)) = R v at p
  change m * (Q v - P v) = Q (fun i => block S (v i)) - P (fun i => block S (v i))
  linarith only [q,p]

/-- The neutral coordinate and the stable block vary in a fixed local chart.
The solution is a smooth family of full Taylor tensors on ℝ × X. -/
theorem parameter_stable_smooth {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set Y} (hU : IsOpen U) (m : Y → ℝ) (S : Y → X →L[ℝ] X)
    (R : Y → StableForm (ℝ × X) j) (hm : ContDiffOn ℝ ∞ m U)
    (hS : ContDiffOn ℝ ∞ S U) (hR : ContDiffOn ℝ ∞ R U)
    (gap : ∀ y ∈ U, ‖S y‖ ≤ 1 ∧ m y ≠ 1 ∧ ‖S y‖ < |m y|) :
    ∃ P : Y → StableForm (ℝ × X) j, ContDiffOn ℝ ∞ P U ∧ ∀ y ∈ U,
      m y • P y - (P y).compContinuousLinearMap (fun _ => block (S y)) = R y := by
  let A := fun y => jetOperator (j:=j) (m y) (block (S y))
  have inv (y : Y) (hy : y ∈ U) : (A y).IsInvertible := by
    obtain ⟨le,ne,lt⟩ := gap y hy
    have bij : Function.Bijective (A y) := (Function.bijective_iff_existsUnique _).mpr
      (parameter_stable_unique (m y) (S y) le ne lt)
    exact ⟨ContinuousLinearEquiv.ofBijective (A y) (LinearMap.ker_eq_bot.mpr bij.1)
      (LinearMap.range_eq_top.mpr bij.2),rfl⟩
  let F := StableForm (ℝ × X) j
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin j => (ℝ × X) →L[ℝ] (ℝ × X)) (F →L[ℝ] F) :=
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin j => ℝ × X) (fun _ : Fin j => ℝ × X) ℝ
  have ht : ContDiff ℝ ∞ T := ContinuousMultilinearMap.contDiff (𝕜 := ℝ)
    (ι:=Fin j) (E:=fun _ => (ℝ × X) →L[ℝ] (ℝ × X)) (F:=F →L[ℝ] F) T
  let L : ℝ →L[ℝ] (F →L[ℝ] F) := ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ F)
  have hl : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=ℝ) (F:=F →L[ℝ] F) L
  refine ⟨fun y => (A y).inverse (R y),?_,?_⟩
  · intro y hy
    have hs := hS.contDiffAt (hU.mem_nhds hy)
    have cs : ContDiffAt ℝ ∞ (fun z => block (S z)) y := by
      have right := (contDiffAt_const (c:=ContinuousLinearMap.inr ℝ ℝ X)).clm_comp
        (hs.clm_comp (contDiffAt_const (c:=ContinuousLinearMap.snd ℝ ℝ X)))
      exact (contDiffAt_const (c:=timePart (X:=X))).add right
    have sh : ContDiffAt ℝ ∞ (fun z => T (fun _ => block (S z))) y :=
      ht.contDiffAt.comp y (contDiffAt_pi.mpr fun _ => cs)
    have sa : ContDiffAt ℝ ∞ A y :=
      (hl.contDiffAt.comp y (hm.contDiffAt (hU.mem_nhds hy))).sub sh
    exact (((inv y hy).contDiffAt_map_inverse.comp y sa).clm_apply
      (hR.contDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  · intro y hy
    exact ((inv y hy).inverse_apply_eq.mp (rfl : (A y).inverse (R y) = _)).symm

#print axioms parameter_stable_unique
#print axioms parameter_stable_smooth
end EoS.R5.Flat.Mixed

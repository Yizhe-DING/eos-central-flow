module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section
noncomputable section
namespace EoS.R5.Flat
open Function

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev StableForm (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (j : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin j => X) ℝ

private theorem pullback_norm {j : ℕ} (S : X →L[ℝ] X) (P : StableForm X j) :
    ‖P.compContinuousLinearMap (fun _ => S)‖ ≤ ‖S‖^j * ‖P‖ := by
  simpa [mul_comm] using P.norm_compContinuousLinearMap_le (fun _ => S)

/-- The gap estimate holds for every solution. -/
theorem homological_bound {j : ℕ} (m : ℝ) (S : X →L[ℝ] X) (P R : StableForm X j)
    (eqn : m • P - P.compContinuousLinearMap (fun _ => S) = R) :
    (|m|-‖S‖^j)*‖P‖ ≤ ‖R‖ := by
  have tri := norm_add_le R (P.compContinuousLinearMap (fun _ => S))
  rw [← sub_eq_iff_eq_add.mp eqn,norm_smul,Real.norm_eq_abs] at tri
  linarith [pullback_norm S P]

/-- Solve m P - P(S·,...,S·) = R by the contraction P ↦ (R+P∘S)/m.
Only the target scalar field of the multilinear forms needs to be complete. -/
theorem homological_unique {j : ℕ} (m : ℝ) (S : X →L[ℝ] X) (R : StableForm X j)
    (gap : ‖S‖^j < |m|) : ∃! P : StableForm X j,
      m • P - P.compContinuousLinearMap (fun _ => S) = R := by
  let A : StableForm X j →L[ℝ] StableForm X j :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => S)
  let F : StableForm X j → StableForm X j := fun P => m⁻¹ • (R + A P)
  have hmpos : 0 < |m| := (pow_nonneg (norm_nonneg S) j).trans_lt gap
  have hm := abs_pos.mp hmpos
  let K : NNReal := ⟨‖S‖^j/|m|, by positivity⟩
  have contract : ContractingWith K F := by
    constructor
    · change ‖S‖^j/|m| < 1
      simpa using (div_lt_iff₀ hmpos).mpr (by simpa using gap)
    · apply lipschitzWith_iff_dist_le_mul.mpr
      intro P Q
      change dist (m⁻¹ • (R + A P)) (m⁻¹ • (R + A Q)) ≤ (‖S‖^j/|m|) * dist P Q
      rw [dist_eq_norm,dist_eq_norm, ← smul_sub m⁻¹ (R + A P) (R + A Q), add_sub_add_left_eq_sub, ← map_sub,
        norm_smul,Real.norm_eq_abs,abs_inv]
      calc
        |m|⁻¹ * ‖A (P-Q)‖ ≤ |m|⁻¹*(‖S‖^j * ‖P-Q‖) :=
          mul_le_mul_of_nonneg_left (pullback_norm S (P-Q)) (inv_nonneg.mpr hmpos.le)
        _ = _ := by ring
  have fixed (P : StableForm X j) :
      IsFixedPt F P ↔ m • P - P.compContinuousLinearMap (fun _ => S) = R := by
    change m⁻¹ • (R+A P) = P ↔ m • P - A P = R
    rw [sub_eq_iff_eq_add]
    constructor
    · intro h
      calc
        m • P = m • (m⁻¹ • (R + A P)) := congrArg (fun z => m • z) h.symm
        _ = R + A P := by rw [smul_smul,mul_inv_cancel₀ hm,one_smul]
    · intro h
      rw [← h,smul_smul,inv_mul_cancel₀ hm,one_smul]
  exact ⟨contract.fixedPoint F,(fixed _).mp contract.fixedPoint_isFixedPt,
    fun P h => contract.fixedPoint_unique ((fixed P).mpr h)⟩

/-- In degree zero the pullback is the identity regardless of S. -/
theorem homological_zero_eq (m : ℝ) (S : X →L[ℝ] X) (P : StableForm X 0) :
    m • P - P.compContinuousLinearMap (fun _ => S) = (m-1) • P := by
  have h : P.compContinuousLinearMap (fun _ => S) = P := by
    ext v
    exact congrArg P (Subsingleton.elim _ _)
  rw [h,sub_smul m (1:ℝ) P,one_smul]

/-- All m apart from the constant resonance m=1 give a unique constant jet. -/
theorem homological_zero_unique (m : ℝ) (hm : m ≠ 1) (S : X →L[ℝ] X) (R : StableForm X 0) :
    ∃! P : StableForm X 0, m • P - P.compContinuousLinearMap (fun _ => S) = R := by
  simp only [homological_zero_eq]
  have h := sub_ne_zero.mpr hm
  refine ⟨(m-1)⁻¹ • R,?_,?_⟩
  · change (m-1) • ((m-1)⁻¹ • R) = R
    rw [smul_smul (m-1) (m-1)⁻¹ R,mul_inv_cancel₀ h,one_smul]
  · intro P hp
    rw [← hp,smul_smul,inv_mul_cancel₀ h,one_smul]

/-- A nonzero stable multiplier and the critical flip multiplier. -/
example (R : StableForm ℝ 1) : ∃! P : StableForm ℝ 1,
    (-1:ℝ) • P - P.compContinuousLinearMap
      (fun _ => (1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ) = R := by
  apply homological_unique
  rw [norm_smul,Real.norm_eq_abs,ContinuousLinearMap.norm_id]
  norm_num

#print axioms homological_bound
#print axioms homological_unique
#print axioms homological_zero_eq
#print axioms homological_zero_unique

end EoS.R5.Flat

module
public import EoS.R5FermiForceDivision
public import EoS.R5FlatProjector
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! R5-04. Target: a locally smooth orthogonal change of the supplied normal
frame with fixed critical axis. Progress: write the local rotation using
two reflections. Next: transport the physical coordinate data. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Filter Set
open scoped ContDiff Topology InnerProductSpace
variable {m q n : ℕ}

private def mirror (u : Vec n) := (ℝ ∙ u).reflection

private theorem mirror_smooth {u : Vec n} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : Vec n => (mirror w).toContinuousLinearEquiv.toContinuousLinearMap) u := by
  let R : Vec n →L[ℝ] Vec n →L[ℝ] Vec n →L[ℝ] Vec n := InnerProductSpace.rankOne ℝ
  have rank : ContDiff ℝ ∞ (fun w : Vec n => R w w) := R.contDiff.clm_apply contDiff_id
  have coeff : ContDiffAt ℝ ∞ (fun w : Vec n => 2 / ‖w‖^2) u :=
    contDiffAt_const.div (((contDiffAt_id (x:=u)).norm ℝ hu).pow 2)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))
  apply ((coeff.smul rank.contDiffAt).sub (contDiffAt_const (c:=ContinuousLinearMap.id ℝ (Vec n)))).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro w
  ext1 z
  change (ℝ ∙ w).reflection z = (2 / ‖w‖^2) • (inner ℝ w z • w) - z
  rw [Submodule.reflection_singleton_apply,smul_smul]
  simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, RCLike.ofReal_real_eq_id, id_eq]
  congr 2
  ring

/-- In a neighborhood of any spectral base point the moving line admits an
orthogonal coordinate map from a fixed standard line. No smoothness of the
representative stored in Flat.Data is needed. -/
theorem local_orthogonal_gauge (D : Flat.Data m q) {y₀ : Vec m} (hy₀ : y₀ ∈ D.openSet) :
    ∃ (U : Set (Vec m)) (O : Vec m → Vec (q+1) ≃ₗᵢ[ℝ] Vec (q+1)),
      IsOpen U ∧ y₀∈U ∧ U⊆D.openSet ∧
      ContDiffOn ℝ ∞ (fun y => (O y).toContinuousLinearEquiv.toContinuousLinearMap) U ∧
      ∀ y ∈ U, D.v y = O y (axis q) ∨ D.v y = -(O y (axis q)) := by
  obtain ⟨V,u,op,mem,sub,reg,base,line⟩ := Flat.Spectrum.local_unit_eigenvector D y₀ hy₀
  let e := D.v y₀
  have eunit : ‖e‖=1 := D.unit y₀ hy₀
  have axunit : ‖axis q‖=1 := by simp [axis,EuclideanSpace.single,PiLp.norm_single]
  let C := (ℝ ∙ (axis q - -e))ᗮ.reflection
  have Caxis : C (axis q) = -e := Submodule.reflection_sub (by rw [axunit,norm_neg,eunit])
  let w (y : Vec m) := -e-u y
  let U := V ∩ w ⁻¹' ({0}ᶜ)
  have sw : ContDiffOn ℝ ∞ w V := contDiffOn_const.sub reg
  have oU : IsOpen U := sw.continuousOn.isOpen_inter_preimage op isOpen_compl_singleton
  have mb : y₀∈U := by
    refine ⟨mem,?_⟩
    change -e-u y₀≠0
    rw [base]
    change -e-e≠0
    intro hz
    have e0 : e=0 := by
      have hh : (2:ℝ) • e = 0 := by rw [two_smul]; abel_nf at hz ⊢; simpa using hz
      exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
    simp [e0] at eunit
  let O (y : Vec m) := C.trans (ℝ ∙ w y)ᗮ.reflection
  refine ⟨U,O,oU,mb,fun y hy => sub hy.1,?_,?_⟩
  · intro y hy
    have hw : w y ≠ 0 := hy.2
    have sr := (mirror_smooth hw).comp y ((sw y hy.1).contDiffAt (op.mem_nhds hy.1))
    have co := sr.neg.clm_comp (contDiffAt_const (c:=C.toContinuousLinearEquiv.toContinuousLinearMap))
    apply (co.congr_of_eventuallyEq ?_).contDiffWithinAt
    apply Filter.Eventually.of_forall
    intro z
    ext1 v
    change (ℝ ∙ w z)ᗮ.reflection (C v) = -((ℝ ∙ w z).reflection (C v))
    exact Submodule.reflection_orthogonal_apply (ℝ ∙ w z) (C v)
  · intro y hy
    have eq : O y (axis q) = u y := by
      change (ℝ ∙ w y)ᗮ.reflection (C (axis q)) = u y
      rw [Caxis]
      exact Submodule.reflection_sub (by rw [norm_neg,eunit,(line y hy.1).1])
    rw [eq]
    exact (line y hy.1).2.2

#print axioms local_orthogonal_gauge
end EoS.R5.FermiCore

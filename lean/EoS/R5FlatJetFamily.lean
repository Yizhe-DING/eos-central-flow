module
public import EoS.R5FlatHomological
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section
noncomputable section
namespace EoS.R5.Flat
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {j : ℕ}

def jetOperator (m : ℝ) (S : X →L[ℝ] X) : StableForm X j →L[ℝ] StableForm X j :=
  m • ContinuousLinearMap.id ℝ _ - ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => S)

private theorem operator_invertible (m : ℝ) (S : X →L[ℝ] X)
    (uniq : ∀ R : StableForm X j, ∃! P : StableForm X j,
      m • P - P.compContinuousLinearMap (fun _ => S) = R) :
    (jetOperator (j:=j) m S).IsInvertible := by
  let A := jetOperator (j:=j) m S
  have bij : Function.Bijective A := (Function.bijective_iff_existsUnique A).mpr uniq
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr bij.1)
    (LinearMap.range_eq_top.mpr bij.2), rfl⟩

private theorem jetOperator_smooth {m : Y → ℝ} {S : Y → (X →L[ℝ] X)} {y : Y}
    (hm : ContDiffAt ℝ ∞ m y) (hS : ContDiffAt ℝ ∞ S y) :
    ContDiffAt ℝ ∞ (fun z => jetOperator (j:=j) (m z) (S z)) y := by
  let F : ContinuousMultilinearMap ℝ (fun _ : Fin j => X →L[ℝ] X)
      (StableForm X j →L[ℝ] StableForm X j) :=
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin j => X) (fun _ : Fin j => X) ℝ
  have cs : ContDiff ℝ ∞ (fun w : Fin j → (X →L[ℝ] X) => F w) :=
    ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (ι := Fin j) (E:=fun _ => X →L[ℝ] X) (F := StableForm X j →L[ℝ] StableForm X j) F
  have smooth : ContDiffAt ℝ ∞ (fun z => F (fun _ => S z)) y :=
    cs.contDiffAt.comp y (contDiffAt_pi.mpr fun _ => hS)
  let L : ℝ →L[ℝ] (StableForm X j →L[ℝ] StableForm X j) :=
    ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ (StableForm X j))
  have hs : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E:=ℝ)
    (F:=StableForm X j →L[ℝ] StableForm X j) L
  have left : ContDiffAt ℝ ∞ (fun z => m z • ContinuousLinearMap.id ℝ (StableForm X j)) y :=
    hs.contDiffAt.comp y hm
  exact left.sub smooth

/-- Smooth coefficients solve the actual linear equation on any open parameter
set on which the stated separation holds. Degree zero uses only m ≠ 1. -/
theorem smooth_jet_solution {U : Set Y} (m : Y → ℝ) (S : Y → X →L[ℝ] X)
    (R : Y → StableForm X j) (hU : IsOpen U) (hm : ContDiffOn ℝ ∞ m U)
    (hS : ContDiffOn ℝ ∞ S U) (hR : ContDiffOn ℝ ∞ R U)
    (gap : ∀ y ∈ U, (j = 0 ∧ m y ≠ 1) ∨ ‖S y‖^j < |m y|) :
    ∃ P : Y → StableForm X j, ContDiffOn ℝ ∞ P U ∧ ∀ y ∈ U,
      m y • P y - (P y).compContinuousLinearMap (fun _ => S y) = R y := by
  let A := fun y => jetOperator (j:=j) (m y) (S y)
  have inv (y : Y) (hy : y ∈ U) : (A y).IsInvertible := by
    apply operator_invertible
    intro r
    obtain ⟨h0,h⟩ | h := gap y hy
    · subst j
      exact homological_zero_unique _ h _ _
    · exact homological_unique _ _ _ h
  refine ⟨fun y => (A y).inverse (R y),?_,?_⟩
  · intro y hy
    have sa := jetOperator_smooth (j:=j)
      (hm.contDiffAt (hU.mem_nhds hy)) (hS.contDiffAt (hU.mem_nhds hy))
    have si := (inv y hy).contDiffAt_map_inverse (𝕜 := ℝ) (n:=∞)
    exact ((si.comp y sa).clm_apply (hR.contDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  · intro y hy
    exact ((inv y hy).inverse_apply_eq.mp (rfl : (A y).inverse (R y) = _)).symm

#print axioms smooth_jet_solution
end EoS.R5.Flat

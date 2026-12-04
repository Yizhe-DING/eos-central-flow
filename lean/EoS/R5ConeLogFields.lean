module
public import EoS.R5ConePhaseFields
public import EoS.R5ConePhaseCoefficients

/- Goal: measure next-footpoint variation of the scalar log source.
Progress: express both sign products intrinsically through the spectral
projector. Next: sum the two actual phase estimates. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Critical
open Flat (Vec Pt)
open Set
open scoped ContDiff
variable {m q : ℕ}

def logCubic (D : Flat.Data m q) (y : Vec m) := 4*Flat.psiEff D y-9*(Flat.phi D y)^2
def logConstant (D : Flat.Data m q) (y : Vec m) := linearTilt D y+6*Flat.phi D y*phaseCenter D y

theorem log_fields_smooth (D : Flat.Data m q) :
    ContDiffOn ℝ ∞ (logCubic D) D.openSet ∧ ContDiffOn ℝ ∞ (logConstant D) D.openSet := by
  let c := Flat.cubicVector D
  let h (y : Vec m) := Flat.VectorCenter.normalGrad D.h (y,0)
  let T := Flat.Spectrum.topProjector D
  have sc := Slaving.cubicVector_smooth D
  have sh := (Slaving.drive_gradient_smooth D).contDiffOn (s:=D.openSet)
  have st := Flat.Spectrum.topProjector_smooth D
  obtain ⟨sq,sl⟩ := even_phase_fields D
  have pphi : ContDiffOn ℝ ∞ (fun y => (Flat.phi D y)^2) D.openSet := by
    apply ((sc.inner ℝ (st.clm_apply sc)).div_const 36).congr
    intro y _
    change (inner ℝ (c y) (D.v y)/6)^2 = inner ℝ (c y) (T y (c y))/36
    rw [Flat.Spectrum.topProjector_apply,real_inner_smul_right,real_inner_comm (D.v y) (c y)]
    ring
  have prod : ContDiffOn ℝ ∞ (fun y => 6*Flat.phi D y*phaseCenter D y) D.openSet := by
    apply (((sc.inner ℝ (st.clm_apply sh)).neg).div D.smoothS (fun y hy => by
      have s := D.top_sep y hy
      linarith [D.gap_le_one])).congr
    intro y _
    have ht : tilt D y = inner ℝ (D.v y) (h y) := by
      rw [real_inner_comm,show h y=Flat.VectorCenter.normalGrad D.h (y,0) from rfl,Flat.VectorCenter.normalGrad,Flat.grad_pairing]; rfl
    change 6*(inner ℝ (c y) (D.v y)/6)*(-tilt D y/D.s y) = -inner ℝ (c y) (T y (h y))/D.s y
    rw [ht,Flat.Spectrum.topProjector_apply,real_inner_smul_right]
    ring
  exact ⟨(contDiffOn_const.mul sq).sub (contDiffOn_const.mul pphi),sl.add prod⟩

theorem log_fields_bounds (D : Flat.Data m q) {S : Set (Vec m)} (hs : IsCompact S)
    (sub : S ⊆ D.openSet) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ S, |logCubic D y| ≤ C ∧ |logConstant D y| ≤ C ∧
      ∀ z ∈ S, |logCubic D z-logCubic D y| ≤ C*‖z-y‖ ∧
        |logConstant D z-logConstant D y| ≤ C*‖z-y‖ := by
  have bound (f : Vec m → ℝ) (sm : ContDiffOn ℝ ∞ f D.openSet) :
      ∃ L : ℝ, ∀ y ∈ S, |f y| ≤ L ∧ ∀ z ∈ S, |f z-f y| ≤ L*‖z-y‖ := by
    obtain ⟨J,lip⟩ : ∃ J, LipschitzOnWith J f S := by
      apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
      intro x hx
      obtain ⟨J,V,hV,v⟩ := ((sm.contDiffAt (D.isOpen.mem_nhds (sub hx))).of_le
        (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
      exact ⟨J,V,mem_nhdsWithin_of_mem_nhds hV,v⟩
    obtain ⟨N,n⟩ := hs.bddAbove_image ((sm.continuousOn.mono sub).abs)
    refine ⟨max N J,fun y hy => ⟨(n (mem_image_of_mem _ hy)).trans (le_max_left ..),?_⟩⟩
    intro z hz
    simpa [Real.norm_eq_abs] using (lip.norm_sub_le hz hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right N (J:ℝ)) (norm_nonneg _))
  obtain ⟨L,lb⟩ := bound _ (log_fields_smooth D).1
  obtain ⟨J,jb⟩ := bound _ (log_fields_smooth D).2
  let C := max 1 (max L J)
  have lc : L ≤ C := (le_max_left ..).trans (le_max_right ..)
  have jc : J ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,le_max_left ..,fun y hy => ⟨((lb y hy).1.trans lc),((jb y hy).1.trans jc),?_⟩⟩
  intro z hz
  exact ⟨((lb y hy).2 z hz).trans (mul_le_mul_of_nonneg_right lc (norm_nonneg _)),
    ((jb y hy).2 z hz).trans (mul_le_mul_of_nonneg_right jc (norm_nonneg _))⟩

#print axioms log_fields_smooth
#print axioms log_fields_bounds
end EoS.R5.Cone.Critical

module

public import EoS.R3TaylorJets

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open Set
open scoped ContDiff
open Taylor

theorem universal_of_differential : TaylorCorrectorStatement := by
  rintro ⟨h,P,C,hF,hh,hP,hC,ident⟩
  refine ⟨fun b l u => h (b,l,u),fun b l u => P (b,l,u),fun b l u => C (b,l,u),?_⟩
  intro B hB
  have diff := fun y hy => (ident y hy).1
  have hx := fun y hy => (ident y hy).2.1
  have cp := fun y hy => (ident y hy).2.2
  obtain ⟨Lf,hLf,ef⟩ := flat_bound (fsmooth hF hh hP) 3 B hB (fflat hF hh hP diff)
  obtain ⟨Lc,hLc,ec⟩ := flat_bound (csmooth hC hP) 2 B hB (cflat hC hP cp)
  obtain ⟨Ld,hLd,ed⟩ := flat_bound (dsmooth hh) 2 B hB (dflat hh hx)
  let box : Set CircleState := Icc ((1/2:ℝ),-B,-B) (B,B,B)
  let major (y : CircleState) := |P y|+|h y|+|C y|+|weight h y|
  have sub : box ⊆ positiveCylinder := by
    intro y hy
    have low : (1/2:ℝ) ≤ y.1 := hy.1.1
    change 0 < y.1
    linarith
  have hc : ContinuousOn major box :=
    (((hP.continuousOn.abs.add hh.continuousOn.abs).add hC.continuousOn.abs).add
      (weight_smooth hh).continuousOn.abs).mono sub
  obtain ⟨Z,hZ⟩ := (isCompact_Icc : IsCompact box).bddAbove_image hc
  let L := max (max Lf Lc) (max Ld Z)
  have fL : Lf ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have cL : Lc ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have dL : Ld ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have zL : Z ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,hLf.trans fL,?_⟩
  intro b l u a w j v t hbp hb hl hu ha hw hj hv ht htL
  let p : Tests := ![b,l,u,a,w,j,v]
  have pbounds (i : Fin 7) : |p i| ≤ B := by fin_cases i <;> assumption
  have hp0 : 1/2 ≤ p 0 := hbp
  have fr := ef t p ht (htL.trans (one_div_le_one_div_of_le (by linarith) fL)) hp0 pbounds
  have cr := ec t p ht (htL.trans (one_div_le_one_div_of_le (by linarith) cL)) hp0 pbounds
  have dr := ed t p ht (htL.trans (one_div_le_one_div_of_le (by linarith) dL)) hp0 pbounds
  have yb : (b,l,u) ∈ box := ⟨⟨hbp,(abs_le.mp hl).1,(abs_le.mp hu).1⟩,
    ⟨(abs_le.mp hb).2,(abs_le.mp hl).2,(abs_le.mp hu).2⟩⟩
  have vv := (hZ (Set.mem_image_of_mem major yb)).trans zL
  dsimp only [major,weight] at vv
  have pnon := abs_nonneg (P (b,l,u))
  have hnon := abs_nonneg (h (b,l,u))
  have cnon := abs_nonneg (C (b,l,u))
  have knon := abs_nonneg (h (b,l,u)*K b l u)
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_,?_,?_⟩
  · exact fr.trans (mul_le_mul_of_nonneg_right fL (pow_nonneg ht.le 3))
  · exact cr.trans (mul_le_mul_of_nonneg_right cL (sq_nonneg t))
  · exact dr.trans (mul_le_mul_of_nonneg_right dL (sq_nonneg t))

example : type_of% universal_of_differential = TaylorCorrectorStatement := rfl
#print axioms universal_of_differential

end EoS.R3.Action

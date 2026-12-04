module
public import EoS.R5FermiPatchGlobal
public import EoS.R5FermiPatchShortWindow

/-! R5-04. Transfer the repaired-cone laws to the original Euclidean GD
in every given Fermi frame. Position, drift and both kinds of window use a
common constant and a common step-size threshold over the entire slow arc. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Patch Set

theorem core_of_split (core : Cone.SplitCoreStatement) : CoreStatement := by
  intro m q d hm D T Y hT flow B M hB hM
  have pre := through_all hm D core hT flow hB hM
  obtain ⟨A,s,hA,hs,obs⟩ := physical_laws D flow pre
  obtain ⟨J,r,τ,hJ,hr,hτ,short⟩ := short_window hm D core hT flow pre
  obtain ⟨H,z,hH,hz,long⟩ := long_window D hT flow pre hτ
  let C := max A (max J H)
  have ac : A≤C := le_max_left ..
  have jc : J≤C := (le_max_left ..).trans (le_max_right ..)
  have hc : H≤C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,min s (min r z),hA.trans_le ac,lt_min hs (lt_min hr hz),?_⟩
  intro ε E p he sm hE eM src entry
  obtain ⟨ase,swin⟩ := le_min_iff.mp sm
  obtain ⟨jse,hse⟩ := le_min_iff.mp swin
  constructor
  · intro k hk
    obtain ⟨dom,pos,amp,drift⟩ := obs ε E p he ase hE eM src entry k hk
    exact ⟨dom,pos.trans (mul_le_mul_of_nonneg_right ac (Real.sqrt_nonneg _)),amp,
      drift.trans (mul_le_mul_of_nonneg_right ac (Real.sqrt_nonneg _))⟩
  · intro k L hL endT u w hu hw
    by_cases small : (L:ℝ)*ε≤τ
    · exact (short ε E p he jse hE eM src entry k L hL endT small u w hu hw).trans
        (mul_le_mul_of_nonneg_right jc (by positivity))
    · exact (long ε E p he hse hE eM src entry k L hL endT (le_of_not_ge small) u w hu hw).trans
        (mul_le_mul_of_nonneg_right hc (by positivity))

theorem flat_core_of_split (core : Cone.SplitCoreStatement) : FlatCoreStatement :=
  fun m q d hm D _ => core_of_split core m q d hm D

#print axioms core_of_split
#print axioms flat_core_of_split
end EoS.R5.FermiCore

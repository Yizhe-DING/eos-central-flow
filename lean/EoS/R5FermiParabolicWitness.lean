module
public import EoS.R5ParabolicFermiData
public import EoS.R5FermiParabolicBaseJets

/-! The curved isometric Fermi witness for the two physical ambient losses.
All flow and drift observables are read from this same Fermi data. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ParabolicTilt
open Flat (Vec)
open Flat.Witness (vec2 vec3 embed factor)

theorem parabolic_fermi_witness : FermiWitnessStatement := by
  obtain ⟨D,dom,hg,hh,hv,hs,hm,hG,hH,hγ⟩ := exists_data
  have at0 : (fun x => D.flat.g (0,x)) = polyNormal 2 0 0 := by
    rw [hg]
    funext x
    simp [pullG, valleySharp, normalCubic, normalQuartic, bend, factor]
  obtain ⟨hcubic,hquartic⟩ := normal_origin_jets D.flat at0 (congrFun hv 0)
  have height : Flat.hV D.flat = paraHeight inverseArc := by
    funext y
    simp [Flat.hV,hh,paraHeight,paraSharp,tubeMap,position,tilt,Flat.Witness.curvedH,
      vec3,abscissa]
  have hd : deriv inverseArc 0 = 1 := by simpa using (inverseArc_derivative 0).deriv
  obtain ⟨vel,variance,rate,T,Y,hT,hY,flow⟩ := para_flow_and_rate inverseArc inverseArc_smooth
    inverseArc_zero hd D.flat hs height dom hcubic hquartic
  have ref : Cone.reference (FermiCore.asCone D) = Robust.ofFlat D.flat := by
    unfold Cone.reference FermiCore.asCone Robust.ofFlat
    dsimp only
    rw [hm]
  refine ⟨D,T,Y,hT,hY,?_,?_,hG,hH,?_,?_,?_,?_⟩
  · change Robust.Flow (Cone.reference (FermiCore.asCone D)) T Y
    rw [ref,Robust.ofFlat_flow]; exact flow
  · intro y _; rw [hm]; rfl
  · intro y _; rw [hγ]; exact ⟨rfl,arc_inverseArc _⟩
  · rw [ref,Robust.ofFlat_flowField]; exact vel
  · change Robust.sigma2 (Cone.reference (FermiCore.asCone D)) 0 = _
    rw [ref,Robust.ofFlat_sigma2]; exact variance
  · change Robust.kappa (Cone.reference (FermiCore.asCone D)) 0 = _
    rw [ref,Robust.ofFlat_kappa]; exact rate

example : type_of% parabolic_fermi_witness = FermiWitnessStatement := rfl
#print axioms parabolic_fermi_witness
end EoS.R5.ParabolicTilt

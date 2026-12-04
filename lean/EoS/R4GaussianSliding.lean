module

public import EoS.R4GaussianSlidingStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss
open MeasureTheory Set

theorem sliding_geometry (z : ℝ) :
    speed slidingData z=1 ∧ normalH slidingData z= -(1+z) ∧ kappa slidingData z=0 := by
  let S (v : ℝ) := 2+v+v^2
  have ds (r : ℝ) : HasDerivAt S (1+2*r) r := by
    have d := ((hasDerivAt_id r).const_add 2).add ((hasDerivAt_id r).pow 2)
    convert d using 1
    · rfl
    · simp
  have st (z : ℝ) : (fun r => slidingData.s (r,z))=S := by
    funext r; simp [S,slidingData,movingMember,R3.sharp]
  have sl (z : ℝ) : slope slidingData z=1 := by rw [slope,st,(ds 0).deriv]; norm_num
  have rrS : rr slidingData.s z=2 := by
    rw [rr,st,show deriv S=fun r => 1+2*r from funext (fun r => (ds r).deriv)]
    simp
  have th (r : ℝ) : HasDerivAt (fun v => slidingData.h (v,z)) (-(1+z)) r := by
    have d := ((hasDerivAt_id r).const_mul (1+z)).const_sub (-z)
    simpa [slidingData,movingMember,R3.tilt] using d
  have no : normalH slidingData z= -(1+z) := (th 0).deriv
  have rh : rr slidingData.h z=0 := by
    rw [rr,show deriv (fun v => slidingData.h (v,z))=fun _ => -(1+z) from funext (fun r => (th r).deriv)]
    simp
  have sp : speed slidingData z=1 := by
    rw [speed,show (fun w => slidingData.h (0,w))=(fun w : ℝ => -w) from by
      funext w; simp [slidingData,movingMember,R3.tilt]]
    have d : HasDerivAt (fun w : ℝ => -w) (-1) z := (hasDerivAt_id z).neg
    rw [d.deriv]; norm_num
  refine ⟨sp,no,?_⟩
  rw [kappa,sp,rrS,rh,no,sl,show slope slidingData=(fun _ => (1:ℝ)) from funext sl]
  norm_num [slidingData,movingMember]

theorem sliding_flow {T : ℝ} : Flow slidingData T id := by
  intro t ht
  change HasDerivAt id (speed slidingData t) t ∧ normalH slidingData t<0
  rw [(sliding_geometry t).1,(sliding_geometry t).2.1]
  exact ⟨hasDerivAt_id t,by linarith only [ht.1]⟩

private theorem sliding_gd (ε : ℝ) (p : Point) : gd slidingData ε p=Sliding.step ε p := by
  unfold gd Sliding.step
  have eq : loss slidingData ε=Sliding.loss ε := funext fun x => funext fun r => funext (sliding_member ε x r)
  rw [eq]

theorem sliding_raw_bridge (ε ν : ℝ) (n : ℕ) (p : Point) (w : Stream) :
    raw slidingData ε ν n p w=slidingRaw ε ν n p w := by
  induction n generalizing p w with
  | zero => rfl
  | succ n ih => simp only [raw,slidingRaw,sliding_gd,ih]

theorem sliding_of_gaussian (general : GaussianWeakLaw) : SlidingNoiseLaw := by
  intro T M η hT hM hη
  obtain ⟨C,μ,hC,hμ,law'⟩ := general slidingData T id hT sliding_flow M η hM hη
  refine ⟨C,μ,hC,hμ,?_⟩
  intro ε ν E x he he' hν hνε hE hEM hx k tk
  have v := law' ε ν E x he he' hν hνε hE hEM hx k tk
  have f (t : ℝ) : factor slidingData id t=1 := by
    simp [factor,funext (fun z => (sliding_geometry z).2.2)]
  have ev : jointExit slidingData ε ν id E x η k=slidingExit ε ν E x η k := by
    ext w
    simp [jointExit,slidingExit,deviation,obs,refPath,f,sliding_raw_bridge,Prod.norm_def,Real.norm_eq_abs]
  rwa [ev] at v

#print axioms sliding_geometry
#print axioms sliding_raw_bridge
end EoS.R4.Gauss

module

public import EoS.R3AreaDifferential
public import EoS.R3TaylorJets

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open Set
open scoped ContDiff
open Taylor

def quarticSource (c : ℝ) (p : CircleState) :=
  -Pphase p+c*(Hphase p*drive p.1 p.2.1*Real.exp (2*p.2.1)+4*p.1*phaseArea p)

theorem quartic_transport (c : ℝ) :
    ∃ R : CircleState → ℝ, Smooth R ∧ Smooth (quarticSource c) ∧
    ∀ p ∈ positiveCylinder, fderiv ℝ R p (phaseField p)=quarticSource c p := by
  obtain ⟨D,sD,dD⟩ := confinement_homological
  obtain ⟨sF,sh,sP,sC,eqs⟩ := physical_differentials
  let R (p : CircleState) := Cphase p+c*(Hphase p*(p.2.2*Real.exp (2*p.2.1)+4*p.2.2^3/3)+2*p.1*D p)
  have sR : ContDiffOn ℝ ∞ R positiveCylinder := by dsimp [R]; fun_prop
  have ss : ContDiffOn ℝ ∞ (quarticSource c) positiveCylinder := by unfold quarticSource drive; fun_prop
  refine ⟨R,sR,ss,?_⟩
  intro p hp
  let e := phaseField p
  have nh := cylinder_open.mem_nhds hp
  have hc := eval_along ((sC.contDiffAt nh).differentiableAt (by simp)) e
  have hh := eval_along ((sh.contDiffAt nh).differentiableAt (by simp)) e
  have hd := eval_along ((sD.contDiffAt nh).differentiableAt (by simp)) e
  rw [(eqs p hp).2.2] at hc
  rw [(eqs p hp).2.1] at hh
  rw [dD p hp] at hd
  have hb : HasDerivAt (fun s => (ray p e s).1) 0 0 := by
    convert (((hasDerivAt_id (0:ℝ)).mul_const e.1).const_add p.1) using 1
    · rfl
    · simp [e,phaseField]
  have hl : HasDerivAt (fun s => (ray p e s).2.1) p.2.2 0 := by
    convert (((hasDerivAt_id (0:ℝ)).mul_const e.2.1).const_add p.2.1) using 1
    · rfl
    · simp [e,phaseField]
  have hu : HasDerivAt (fun s => (ray p e s).2.2) (drive p.1 p.2.1) 0 := by
    convert (((hasDerivAt_id (0:ℝ)).mul_const e.2.2).const_add p.2.2) using 1
    · rfl
    · simp [e,phaseField]
  have poly := (hu.mul (hl.const_mul 2).exp).add (((hu.pow 3).const_mul 4).div_const 3)
  have out := (eval_along ((sR.contDiffAt nh).differentiableAt (by simp)) e).unique
    (hc.add (((hh.mul poly).add ((hb.const_mul 2).mul hd)).const_mul c))
  simp only [ray,zero_smul,add_zero,zero_mul,mul_zero,zero_add] at out
  rw [out]
  unfold quarticSource drive
  ring

end EoS.R3.Action

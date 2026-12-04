module

public import EoS.R4ActionStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Action

open EoS.R3.Action Set
open scoped ContDiff

def primitive (a lam c : ℝ) (p : CircleState) : ℝ :=
  let u := p.2.2
  let f := drive p.1 p.2.1
  (a^2-lam)*(u^3/6-u*f/2) +
    ((2*a^2-lam)/2+2*c)*(f*u-2*u^3/3) - 2*p.1*c*u

/-- Decomposition into a multiple of kinetic energy and a derivative along
the oscillator. Its coefficients depend only on the jets at the critical face. -/
theorem primitive_rate (a lam h c : ℝ) (p : CircleState) :
    fderiv ℝ (primitive a lam c) p (phaseField p) =
      source a lam h c p-rate a lam h c p.1*p.2.2^2 := by
  let e := phaseField p
  let f := drive p.1 p.2.1
  have sm : ContDiff ℝ ∞ (primitive a lam c) := by unfold primitive drive; fun_prop
  have hh := eval_along (sm.differentiable (by simp) p) e
  have hb : HasDerivAt (fun s => (ray p e s).1) 0 0 := by
    convert (((hasDerivAt_id (0:ℝ)).mul_const e.1).const_add p.1) using 1
    · rfl
    · simp [e,phaseField]
  have hl : HasDerivAt (fun s => (ray p e s).2.1) p.2.2 0 := by
    convert (((hasDerivAt_id (0:ℝ)).mul_const e.2.1).const_add p.2.1) using 1
    · rfl
    · simp [e,phaseField]
  have hu : HasDerivAt (fun s => (ray p e s).2.2) f 0 := by
    convert (((hasDerivAt_id (0:ℝ)).mul_const e.2.2).const_add p.2.2) using 1
    · rfl
    · simp [e,phaseField,f]
  have hf := hb.sub (((hl.const_mul 2).exp).div_const 2)
  have dk := ((hu.pow 3).div_const 6).sub ((hu.mul hf).div_const 2)
  have dd := (hf.mul hu).sub (((hu.pow 3).const_mul 2).div_const 3)
  have db := (((hb.const_mul 2).mul_const c).mul hu)
  have res := hh.unique (((dk.const_mul (a^2-lam)).add (dd.const_mul ((2*a^2-lam)/2+2*c))).sub db)
  simp only [ray,zero_smul,add_zero] at res
  rw [res]
  simp only [Pi.sub_apply,zero_smul,add_zero,f,source,rate,drive] 
  ring

def primitiveArea (D : CircleState → ℝ) (a lam h c w : ℝ) (p : CircleState) :=
  w*Cphase p + (rate a lam h c p.1/2)*D p - Hphase p*primitive a lam c p

theorem primitive_area_rate (D : CircleState → ℝ) (sD : Taylor.Smooth D)
    (dD : ∀ p ∈ positiveCylinder, fderiv ℝ D p (phaseField p) = 2*(phaseArea p-Hphase p*p.2.2^2))
    (a lam h c w : ℝ) :
    Taylor.Smooth (primitiveArea D a lam h c w) ∧ ∀ p ∈ positiveCylinder,
      fderiv ℝ (primitiveArea D a lam h c w) p (phaseField p) +
      w*Pphase p+Hphase p*source a lam h c p = rate a lam h c p.1*phaseArea p := by
  obtain ⟨_,sh,_,sC,eqs⟩ := physical_differentials
  let R := primitiveArea D a lam h c w
  have sPoly : ContDiff ℝ ∞ (primitive a lam c) := by unfold primitive drive; fun_prop
  have sR : Taylor.Smooth R := by
    change ContDiffOn ℝ ∞ (fun p => w*Cphase p + (rate a lam h c p.1/2)*D p - Hphase p*primitive a lam c p) positiveCylinder
    unfold rate; fun_prop
  refine ⟨sR,?_⟩
  intro p hp
  let e := phaseField p
  have nh := cylinder_open.mem_nhds hp
  have hc := eval_along ((sC.contDiffAt nh).differentiableAt (by simp)) e
  have hh := eval_along ((sh.contDiffAt nh).differentiableAt (by simp)) e
  have hd := eval_along ((sD.contDiffAt nh).differentiableAt (by simp)) e
  have he := eval_along (sPoly.differentiable (by simp) p) e
  rw [(eqs p hp).2.2] at hc
  rw [(eqs p hp).2.1] at hh
  rw [dD p hp] at hd
  rw [primitive_rate a lam h c p] at he
  have hb : HasDerivAt (fun s => (ray p e s).1) 0 0 := by
    convert (((hasDerivAt_id (0:ℝ)).mul_const e.1).const_add p.1) using 1
    · rfl
    · simp [e,phaseField]
  have hk := ((((hb.const_mul (2*a^2-lam+4*c)).sub_const h).div_const 2).mul hd)
  have res := (eval_along ((sR.contDiffAt nh).differentiableAt (by simp)) e).unique
    (((hc.const_mul w).add hk).sub (hh.mul he))
  simp only [ray,zero_smul,add_zero] at res
  rw [res]
  dsimp only [rate] at *
  ring

theorem homological : HomologicalStatement := by
  intro a lam h φ ψ w ha
  obtain ⟨D,sD,dD⟩ := confinement_homological
  obtain ⟨sR,eq⟩ := primitive_area_rate D sD dD a lam h (4*ψ-9*φ^2) w
  refine ⟨fun p => primitiveArea D a lam h (4*ψ-9*φ^2) w p/a,sR.div_const a,?_⟩
  intro p hp
  have nh := cylinder_open.mem_nhds hp
  have d := (eval_along ((sR.contDiffAt nh).differentiableAt (by simp)) (phaseField p)).div_const a
  have q := (eval_along (((sR.div_const a).contDiffAt nh).differentiableAt (by simp)) (phaseField p)).unique d
  rw [q]
  field_simp
  have hh := eq p hp
  unfold rate at hh
  linear_combination hh

example : type_of% homological = HomologicalStatement := rfl
#print axioms homological
end EoS.R4.Action

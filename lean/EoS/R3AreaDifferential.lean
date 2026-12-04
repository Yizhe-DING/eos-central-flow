module

public import EoS.R3PhysicalData
public import EoS.R3AreaCircle
public import EoS.R3ChartCoords
public import EoS.R3DifferentialStatement
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open Set Filter Topology
open scoped ContDiff

def Hphase (p : CircleState) := radialPeriod density (wellFrame p)/rootB p
def Pphase (p : CircleState) :=
  (radialAction density (wellFrame p) - radialPeriod density (wellFrame p) *
    ((wellFrame p).2.2^2+(wellFrame p).2.1*deriv chartG (displacement p)))/(2*rootB p)

def Cphase (p : CircleState) := circlePrimitive (circleSource density) (wellFrame p)

def PhysicalDifferentials : Prop :=
  ContDiffOn ℝ ∞ phaseArea positiveCylinder ∧
  ContDiffOn ℝ ∞ Hphase positiveCylinder ∧ ContDiffOn ℝ ∞ Pphase positiveCylinder ∧
  ContDiffOn ℝ ∞ Cphase positiveCylinder ∧ ∀ p ∈ positiveCylinder,
    (∀ e : CircleState, fderiv ℝ phaseArea p e =
      Pphase p*e.1 + Hphase p*(-drive p.1 p.2.1*e.2.1+p.2.2*e.2.2)) ∧
    fderiv ℝ Hphase p (phaseField p) = 0 ∧ fderiv ℝ Cphase p (phaseField p) = -Pphase p

private theorem derivatives_of_area_identity
    (areaId : ∀ p ∈ positiveCylinder,
      phaseArea p = rootB p*radialAction density (wellFrame p)) : PhysicalDifferentials := by
  have fh := (radialPeriod_smooth density_smooth).contDiffOn.comp frame_smooth
    (mapsTo_univ _ _)
  have fj := (radialAction_smooth density_smooth).contDiffOn.comp frame_smooth
    (mapsTo_univ _ _)
  have fc := (circle_primitive_smooth _ (source_smooth density_smooth)).1.comp frame_smooth
    (show MapsTo wellFrame positiveCylinder positiveCylinder from fun _ hp => hp)
  have smoothF : ContDiffOn ℝ ∞ phaseArea positiveCylinder := (root_smooth.mul fj).congr areaId
  have smoothH : ContDiffOn ℝ ∞ Hphase positiveCylinder :=
    fh.div root_smooth (fun _ hp => (root_positive hp).ne')
  have hdisp : ContDiffOn ℝ ∞ displacement positiveCylinder := by
    unfold displacement center
    fun_prop (disch := intros p hp; change 0<p.1 at hp; positivity)
  have smoothP : ContDiffOn ℝ ∞ Pphase positiveCylinder := by
    have hc := frame_smooth
    have hder := (contDiff_infty_iff_deriv.mp chart_smooth).2
    have hs := root_smooth
    have d := hder.contDiffOn.comp hdisp (mapsTo_univ _ _)
    apply ContDiffOn.div (fj.sub (fh.mul ((hc.snd.snd.pow 2).add (hc.snd.fst.mul d))))
      (contDiffOn_const.mul hs)
    intro p hp
    exact mul_ne_zero (by norm_num) (root_positive hp).ne'
  refine ⟨smoothF,smoothH,smoothP,fc,?_⟩
  intro p hp
  let q := wellFrame p
  let r := rootB p
  let a := deriv chartG (displacement p)
  let M := radialPeriod density q
  let J := radialAction density q
  have hr : 0 < r := root_positive hp
  have hr2 : r^2=p.1 := root_sq hp
  have hy : q.2.2*r=p.2.2 := by change p.2.2/r*r=_; field_simp
  have hJ (e : CircleState) : HasDerivAt (fun s => radialAction density (wellFrame (ray p e s)))
      (M*(q.2.1*(frameDot p e).2.1+q.2.2*(frameDot p e).2.2)) 0 := by
    have hh := ((radialAction_smooth density_smooth).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (frame_along hp e) (by simp [ray,q])
    rw [radial_fderiv density_smooth] at hh
    exact hh
  have dg : drive p.1 p.2.1 = -p.1*q.2.1*a := frame_force hp
  have hj (e : CircleState) : fderiv ℝ phaseArea p e =
      Pphase p*e.1+Hphase p*(-drive p.1 p.2.1*e.2.1+p.2.2*e.2.2) := by
    have h := (root_along hp e).mul (hJ e)
    have near : (fun s => phaseArea (ray p e s)) =ᶠ[𝓝 0] fun s =>
        rootB (ray p e s)*radialAction density (wellFrame (ray p e s)) := by
      have hc : Continuous (ray p e) := by unfold ray; fun_prop
      have h0 : ray p e 0 ∈ positiveCylinder := by simpa [ray] using hp
      filter_upwards [hc.continuousAt (cylinder_open.mem_nhds h0)] with x hx
      exact areaId _ hx
    have res := (eval_along ((smoothF.contDiffAt (cylinder_open.mem_nhds hp)).differentiableAt (by simp)) e).unique (h.congr_of_eventuallyEq near)
    rw [res,dg]
    simp only [ray,zero_smul,add_zero]
    change e.1/(2*r)*J + r*(M*(q.2.1*(a*(e.2.1-e.1/(2*r^2)))+
      q.2.2*(e.2.2/r-q.2.2*e.1/(2*r^2)))) =
      (J-M*(q.2.2^2+q.2.1*a))/(2*r)*e.1+(M/r)*(-(-p.1*q.2.1*a)*e.2.1+p.2.2*e.2.2)
    rw [←hr2,←hy]; field_simp; ring
  refine ⟨hj,?_,?_⟩
  · have hh := ((radialPeriod_smooth density_smooth).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (frame_along hp (phaseField p)) (by simp [ray,q])
    rw [fast_frame hp,map_smul,period_angular density_smooth,smul_zero] at hh
    have h := hh.div (root_along hp (phaseField p)) (by simpa [ray] using hr.ne')
    have out := (eval_along ((smoothH.contDiffAt (cylinder_open.mem_nhds hp)).differentiableAt (by simp)) (phaseField p)).unique h
    simpa [rootDot,phaseField] using out
  · have hq : q ∈ positiveCylinder := hp
    have dc := ((circle_primitive_smooth _ (source_smooth density_smooth)).1.contDiffAt
      (cylinder_open.mem_nhds hq)).differentiableAt (by simp)
    have hh := dc.hasFDerivAt.comp_hasDerivAt_of_eq 0 (frame_along hp (phaseField p)) (by simp [ray,q])
    have angular := circle_generator (source_smooth density_smooth) hq
    change fderiv ℝ _ q (angularVector (wellFrame p)) = _ at angular
    rw [fast_frame hp,map_smul,angular,source_mean_zero density_smooth,sub_zero] at hh
    have out := (eval_along ((fc.contDiffAt (cylinder_open.mem_nhds hp)).differentiableAt (by simp)) (phaseField p)).unique hh
    change fderiv ℝ Cphase p (phaseField p) = _ at out
    rw [out]
    change (r*a)*((M*(q.2.2^2*density q.2.1+q.2.1)-J*density q.2.1)/(2*p.1)) =
      -((J-M*(q.2.2^2+q.2.1*a))/(2*r))
    have recip : density q.2.1*a=1 := density_recip _
    rw [←hr2]
    field_simp
    linear_combination (M*q.2.2^2-J)*recip

theorem physical_differentials : PhysicalDifferentials :=
  derivatives_of_area_identity (fun _ hp => envF_eq_circle hp)

theorem differential_corrector : DifferentialCorrector :=
  ⟨Hphase,Pphase,Cphase,physical_differentials⟩

/-- The extra averaged term for the first-round confinement model. -/
theorem confinement_homological : ∃ D : CircleState → ℝ,
    ContDiffOn ℝ ∞ D positiveCylinder ∧ ∀ p ∈ positiveCylinder,
      fderiv ℝ D p (phaseField p) = 2*(phaseArea p-Hphase p*p.2.2^2) := by
  let D (p : CircleState) := -4*p.1*Cphase p - 2*Hphase p*p.2.2
  obtain ⟨_,hH,_,hC,H⟩ := physical_differentials
  have smooth : ContDiffOn ℝ ∞ D positiveCylinder := by dsimp [D]; fun_prop
  refine ⟨D,smooth,?_⟩
  intro p hp
  have nh := cylinder_open.mem_nhds hp
  let e := phaseField p
  have hc := eval_along ((hC.contDiffAt nh).differentiableAt (by simp)) e
  have hh := eval_along ((hH.contDiffAt nh).differentiableAt (by simp)) e
  rw [(H p hp).2.2] at hc
  rw [(H p hp).2.1] at hh
  have hb : HasDerivAt (fun s => (ray p e s).1) 0 0 := by
    convert (((hasDerivAt_id (0:ℝ)).mul_const e.1).const_add p.1) using 1
    · rfl
    · simp [e,phaseField]
  have hu : HasDerivAt (fun s => (ray p e s).2.2) (drive p.1 p.2.1) 0 := by
    convert (((hasDerivAt_id (0:ℝ)).mul_const e.2.2).const_add p.2.2) using 1
    · rfl
    · simp [e,phaseField]
  have res := (eval_along ((smooth.contDiffAt nh).differentiableAt (by simp)) e).unique
    (((hb.const_mul (-4)).mul hc).sub ((hh.const_mul 2).mul hu))
  simp only [ray,zero_smul,add_zero,zero_mul,mul_zero,zero_add] at res
  rw [res]
  have ℓ := envF_eq_circle (l:=p.2.1) (u:=p.2.2) (show 0<p.1 from hp)
  change phaseArea p = rootB p*radialAction density (wellFrame p) at ℓ
  rw [ℓ,frame_force hp]
  let r := rootB p
  let q := wellFrame p
  let a := deriv chartG (displacement p)
  let M := radialPeriod density q
  let J := radialAction density q
  have hr : 0<r := root_positive hp
  have hsq : r^2=p.1 := root_sq hp
  have hy : q.2.2*r=p.2.2 := by change p.2.2/r*r=_; field_simp
  change -4*p.1*(-((J-M*(q.2.2^2+q.2.1*a))/(2*r))) -
      2*(M/r)*(-p.1*q.2.1*a) = 2*(r*J-(M/r)*p.2.2^2)
  rw [← hsq,← hy]; field_simp; ring

#print axioms differential_corrector
end EoS.R3.Action

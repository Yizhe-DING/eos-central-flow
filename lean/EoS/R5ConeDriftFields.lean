module
public import EoS.R5ConePairAction
public import EoS.R5ConeMetricRate
public import EoS.R5ConePhaseFields
public import EoS.R5ConePhaseCoefficients
public import EoS.R5ConeActionConfinement

/-! Slow coefficient fields of the variable-metric pair. Only the spectral
projector enters the even combinations of the two signed odd fields. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric.Fields
open Cone Cone.Critical ConeAction.Pair
open Flat (Vec)
open scoped ContDiff Topology
variable {m q : ℕ}

abbrev a (D : Cone.Data m q) := Robust.slope (reference D)
def b (D : Cone.Data m q) (y : Vec m) := Cone.sigma2 D y/2
abbrev F (D : Cone.Data m q) := Robust.flowField (reference D)
def n (D : Cone.Data m q) (y : Vec m) := (a D y)⁻¹ • Robust.metricGrad D.metric D.flat.s y
def lam (D : Cone.Data m q) (y : Vec m) := fderiv ℝ (a D) y (n D y)
def beta (D : Cone.Data m q) (y : Vec m) := fderiv ℝ (b D) y (n D y)
def adot (D : Cone.Data m q) (y : Vec m) := fderiv ℝ (a D) y (F D y)
def bdot (D : Cone.Data m q) (y : Vec m) := fderiv ℝ (b D) y (F D y)
def hessTilt (D : Cone.Data m q) (y : Vec m) :=
  -(lam D y*b D y+a D y*beta D y-adot D y/a D y)

def raw (D : Cone.Data m q) (y : Vec m) (l P : ℝ) : State := fun i => match i with
  | .slope => a D y
  | .confinement => b D y
  | .logAmp => l
  | .momentum => P
  | .sharpHess => lam D y
  | .tiltHess => hessTilt D y
  | .cubic => 4*Flat.psiEff D.flat y-9*(Flat.phi D.flat y)^2
  | .transverse => linearTilt D.flat y+6*Flat.phi D.flat y*phaseCenter D.flat y
  | .confSpeed => bdot D y
  | .slopeSpeed => adot D y

theorem scales_smooth (D : Cone.Data m q) {y : Vec m} (hy : y ∈ Confinement.regular D) :
    ContDiffAt ℝ ∞ (a D) y ∧ ContDiffAt ℝ ∞ (b D) y ∧ ContDiffAt ℝ ∞ (F D) y ∧ ContDiffAt ℝ ∞ (n D) y := by
  have ss := ConeMetric.smooth_grad D.metric D.flat.isOpen hy.1
    ((D.flat.smoothS y hy.1).contDiffAt (D.flat.isOpen.mem_nhds hy.1))
  have sh := ConeMetric.smooth_grad D.metric D.flat.isOpen hy.1
    ((D.flat.smoothH.comp (contDiff_id.prodMk contDiff_const)).contDiffAt (x:=y) (f:=Flat.hV D.flat))
  have sg := ((D.metric.smooth y hy.1).contDiffAt (D.flat.isOpen.mem_nhds hy.1))
  have sa : ContDiffAt ℝ ∞ (a D) y := (ss.inner ℝ (sg.clm_apply ss)).sqrt (by
    intro eq
    have hz : a D y=0 := (congrArg Real.sqrt eq).trans Real.sqrt_zero
    exact hy.2.2.ne' hz)
  have sb : ContDiffAt ℝ ∞ (Robust.b (reference D)) y := (ss.inner ℝ (sg.clm_apply sh)).neg
  have sB : ContDiffAt ℝ ∞ (b D) y := ((contDiffAt_const.mul sb).div (sa.pow 2) (pow_ne_zero _ hy.2.2.ne')).div_const 2
  exact ⟨sa,sB,sh.neg.sub (sB.smul ss),(sa.inv hy.2.2.ne').smul ss⟩

private theorem smooth_products (D : Flat.Data m q) {y : Vec m} (hy : y ∈ D.openSet) :
    ContDiffAt ℝ ∞ (fun z => (Flat.phi D z)^2) y ∧
    ContDiffAt ℝ ∞ (fun z => 6*Flat.phi D z*phaseCenter D z) y := by
  let C := Flat.cubicVector D
  let H := fun z => Flat.VectorCenter.normalGrad D.h (z,0)
  let proj := Flat.Spectrum.topProjector D
  have nh := D.isOpen.mem_nhds hy
  have sc := ((Slaving.cubicVector_smooth D) y hy).contDiffAt nh
  have sh := (Slaving.drive_gradient_smooth D).contDiffAt (x:=y)
  have sp := ((Flat.Spectrum.topProjector_smooth D) y hy).contDiffAt nh
  have sn : D.s y ≠ 0 := by linarith [D.top_sep y hy,D.gap_le_one]
  have htilt (z : Vec m) : tilt D z = inner ℝ (D.v z) (H z) := by
    dsimp only [H]
    rw [real_inner_comm,Flat.VectorCenter.normalGrad,Flat.grad_pairing]; rfl
  constructor
  · have eqn : (fun z => (Flat.phi D z)^2) = fun z => inner ℝ (C z) (proj z (C z))/36 := by
      funext z; rw [Flat.Spectrum.topProjector_apply,real_inner_smul_right]
      unfold Flat.phi; dsimp only [C]; rw [real_inner_comm (D.v z)]; ring
    rw [eqn]
    exact (sc.inner ℝ (sp.clm_apply sc)).div_const _
  · have eqn : (fun z => 6*Flat.phi D z*phaseCenter D z) = fun z => -inner ℝ (C z) (proj z (H z))/D.s z := by
      funext z; rw [Flat.Spectrum.topProjector_apply,real_inner_smul_right,phaseCenter,htilt]
      unfold Flat.phi; dsimp only [C]; ring
    rw [eqn]
    exact (sc.inner ℝ (sp.clm_apply sh)).neg.div ((D.smoothS y hy).contDiffAt nh) sn

/-- Joint smoothness in the base of every slow coefficient, including the
apparent products of signed fields in the log-amplitude forcing. -/
theorem slow_smooth (D : Cone.Data m q) {y : Vec m} (hy : y ∈ Confinement.regular D) (l P : ℝ) :
    ContDiffAt ℝ ∞ (fun z => raw D z l P) y ∧ ContDiffAt ℝ ∞ (beta D) y := by
  obtain ⟨sa,sb,sF,sn⟩ := scales_smooth D hy
  obtain ⟨sφ,sφβ⟩ := smooth_products D.flat hy.1
  have nh := D.flat.isOpen.mem_nhds hy.1
  obtain ⟨sp,st⟩ := even_phase_fields D.flat
  have spsi := (sp y hy.1).contDiffAt nh
  have stilt := (st y hy.1).contDiffAt nh
  have da := sa.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  have db := sb.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  have sl : ContDiffAt ℝ ∞ (lam D) y := da.clm_apply sn
  have sβ : ContDiffAt ℝ ∞ (beta D) y := db.clm_apply sn
  have sad : ContDiffAt ℝ ∞ (adot D) y := da.clm_apply sF
  have sbd : ContDiffAt ℝ ∞ (bdot D) y := db.clm_apply sF
  have sH : ContDiffAt ℝ ∞ (hessTilt D) y := (((sl.mul sb).add (sa.mul sβ)).sub (sad.div sa hy.2.2.ne')).neg
  refine ⟨contDiffAt_pi.mpr ?_,sβ⟩
  intro i
  cases i <;> first | exact sa | exact sb | exact sl | exact sH | exact sbd | exact sad | exact contDiffAt_const | exact (contDiffAt_const.mul spsi).sub (contDiffAt_const.mul sφ) | exact stilt.add sφβ

/-- The drift of the raw coefficient state is exactly the frozen, covariant
κ. The correction will move its arguments by O(δ) over a bounded phase box. -/
theorem drift_eq (D : Cone.Data m q) {y : Vec m} (hy : y ∈ Confinement.regular D) (l P : ℝ) :
    drift (raw D y l P) = Cone.kappa D y := by
  obtain ⟨hs,hh⟩ := normal_coefficients (reference D) hy.1 hy.2.2
  change lam D y = _ at hs
  change lam D y*b D y+a D y*beta D y-adot D y/a D y = _ at hh
  have h : hessTilt D y = Robust.metricHessDiag D.metric (Flat.hV D.flat) y (n D y) := by
    unfold hessTilt; rw [hh,neg_neg]; rfl
  have sa := (scales_smooth D hy).1.differentiableAt (by simp)
  have logeq := (sa.hasFDerivAt.log hy.2.2.ne').fderiv
  change _ = Robust.kappa (reference D) y
  rw [ConeAction.kappa_rate (reference D) y]
  change R4.Action.rate (a D y) (lam D y) (hessTilt D y) _ (b D y) + adot D y/a D y = _
  rw [show lam D y = Robust.metricHessDiag D.metric D.flat.s y (n D y) from hs,h]
  change _ + _ = _ + fderiv ℝ (fun z => Real.log (a D z)) y (F D y)
  rw [logeq]
  congr 1
  simp [adot,div_eq_inv_mul]

#print axioms slow_smooth
#print axioms drift_eq
end EoS.R5.ConeMetric.Fields

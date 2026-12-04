module
public import EoS.R5ConeMetricDerivatives
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The two geometric coefficients needed after deleting the oscillatory
normal displacement from the slow parameters. All derivatives come from
the frozen variable metric and its Koszul Hessian. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric
open Flat (Vec)
open Robust (Metric metricGrad pairing)
open Set Filter
open scoped ContDiff Topology
variable {m q : ℕ}

private theorem smooth_pair (D : Robust.Data m q) {y : Vec m} (hy : y∈D.flat.openSet)
    {f h : Vec m → ℝ} (sf : ContDiffAt ℝ ∞ f y) (sh : ContDiffAt ℝ ∞ h y) :
    ContDiffAt ℝ ∞ (gradPair D.metric f h) y :=
  ContDiffAt.inner ℝ (smooth_grad D.metric D.flat.isOpen hy sf)
    (((D.metric.smooth y hy).contDiffAt (D.flat.isOpen.mem_nhds hy)).clm_apply
      (smooth_grad D.metric D.flat.isOpen hy sh))

private theorem slope_sq (D : Robust.Data m q) {y : Vec m} (hy : y∈D.flat.openSet) :
    (Robust.slope D y)^2 = gradPair D.metric D.flat.s D.flat.s y := by
  apply Real.sq_sqrt
  by_cases h : metricGrad D.metric D.flat.s y = 0
  · simp [pairing,h]
  · exact (D.metric.pos y hy _ h).le

private theorem scale_fields (D : Robust.Data m q) {y : Vec m} (hy : y∈D.flat.openSet)
    (ha : 0<Robust.slope D y) :
    ContDiffAt ℝ ∞ (Robust.slope D) y ∧
    ContDiffAt ℝ ∞ (fun z => Robust.sigma2 D z/2) y := by
  have ss := (D.flat.smoothS y hy).contDiffAt (D.flat.isOpen.mem_nhds hy)
  have sh : ContDiff ℝ ∞ (Flat.hV D.flat) := D.flat.smoothH.comp (contDiff_id.prodMk contDiff_const)
  have a : ContDiffAt ℝ ∞ (Robust.slope D) y :=
    (smooth_pair D hy ss ss).sqrt (by rw [← slope_sq D hy]; exact (sq_pos_of_pos ha).ne')
  refine ⟨a,?_⟩
  have b : ContDiffAt ℝ ∞ (Robust.b D) y := (smooth_pair D hy ss sh.contDiffAt).neg
  exact ((contDiffAt_const.mul b).div (a.pow 2) (pow_ne_zero _ ha.ne')).div_const 2

/-- At every regular chart point, the normal slope derivative equals the
covariant sharpness Hessian. The normal derivative of the tilt forcing
also contains the tangential transport of the slope. -/
theorem normal_coefficients (D : Robust.Data m q) {y : Vec m} (hy : y∈D.flat.openSet)
    (ha : 0<Robust.slope D y) :
    let a := Robust.slope D
    let B := fun z => Robust.sigma2 D z/2
    let n := (a y)⁻¹ • metricGrad D.metric D.flat.s y
    let da := fderiv ℝ a y
    da n = Robust.metricHessDiag D.metric D.flat.s y n ∧
      da n * B y + a y * fderiv ℝ B y n - da (Robust.flowField D y)/(a y) =
        -Robust.metricHessDiag D.metric (Flat.hV D.flat) y n := by
  let a := Robust.slope D
  let B := fun z => Robust.sigma2 D z/2
  let s := D.flat.s
  let h := Flat.hV D.flat
  let k := metricGrad D.metric h y
  let g := metricGrad D.metric s y
  let n := (a y)⁻¹ • g
  let da := fderiv ℝ a y
  have ay : 0<a y := ha
  have ss : ContDiffAt ℝ ∞ s y := (D.flat.smoothS y hy).contDiffAt (D.flat.isOpen.mem_nhds hy)
  have sh : ContDiff ℝ ∞ h := D.flat.smoothH.comp (contDiff_id.prodMk contDiff_const)
  have ⟨sa,sb⟩ := scale_fields D hy ha
  have ad : DifferentiableAt ℝ a y := sa.differentiableAt (by simp)
  have bd : DifferentiableAt ℝ B y := sb.differentiableAt (by simp)
  have gn : g = a y • n := by simp [n,smul_smul,ay.ne']
  have p := D.flat.isOpen
  have sa2 : (fun z => a z*a z) =ᶠ[𝓝 y] gradPair D.metric s s := by
    filter_upwards [p.mem_nhds hy] with z hz using (pow_two (a z)).symm.trans (slope_sq D hz)
  have d2 (w : Vec m) : 2*a y*da w =
      2*second s y w g - metricJet D.metric y w g g := by
    have H := congrArg (fun L : Vec m →L[ℝ] ℝ => L w) (sa2.fderiv_eq (𝕜:=ℝ))
    change fderiv ℝ (a*a) y w = fderiv ℝ (gradPair D.metric s s) y w at H
    rw [(ad.hasFDerivAt.mul ad.hasFDerivAt).fderiv,gradPair_deriv _ p hy ss ss] at H
    change a y*da w+a y*da w=second s y w g+second s y w g-metricJet D.metric y w g g at H
    linarith
  have jet (w : Vec m) : 2*da w =
      2*second s y w n - a y*metricJet D.metric y w n n := by
    have H := d2 w
    rw [gn] at H
    simp only [second,metricJet_apply _ p hy,map_smul,smul_eq_mul,real_inner_smul_left,
      real_inner_smul_right] at H ⊢
    apply (mul_left_cancel₀ ay.ne')
    nlinarith only [H]
  have pb : (fun z => a z*a z*B z) =ᶠ[𝓝 y] (fun z => -gradPair D.metric s h z) := by
    filter_upwards [sa.continuousAt.eventually (Ioi_mem_nhds ha)] with z hz
    change Robust.slope D z*Robust.slope D z*(2*(-gradPair D.metric s h z)/(Robust.slope D z)^2/2) = _
    field_simp [hz.ne']
  have db : (a y)^2*fderiv ℝ B y n + 2*a y*da n*B y =
      -(second s y n k + second h y n g - metricJet D.metric y n k g) := by
    have H := congrArg (fun L : Vec m →L[ℝ] ℝ => L n) (pb.fderiv_eq (𝕜:=ℝ))
    have mg : DifferentiableAt ℝ (gradPair D.metric s h) y :=
      (smooth_pair D hy ss sh.contDiffAt).differentiableAt (by simp)
    change fderiv ℝ (a*a*B) y n = fderiv ℝ (-gradPair D.metric s h) y n at H
    rw [((ad.hasFDerivAt.mul ad.hasFDerivAt).mul bd.hasFDerivAt).fderiv,
      mg.hasFDerivAt.neg.fderiv] at H
    change (a y*a y)*fderiv ℝ B y n + B y*(a y*da n+a y*da n) =
        -(fderiv ℝ (gradPair D.metric s h) y n) at H
    rw [gradPair_deriv _ p hy ss sh.contDiffAt] at H
    nlinarith only [H]
  have comm : second s y n k = second s y k n :=
    ss.isSymmSndFDerivAt (by simp) n k
  have lin : da (Robust.flowField D y) = -da k - B y*(a y*da n) := by
    change da (-k - B y • g) = _
    rw [gn,map_sub,map_neg,map_smul,map_smul]; rfl
  change da n = Robust.metricHessDiag _ s y n ∧ _ = -Robust.metricHessDiag _ h y n
  constructor
  · unfold Robust.metricHessDiag
    rw [← second_eq s ss,christoffel_test _ p hy]
    change da n = second s y n n - (metricJet D.metric y n g n - metricJet D.metric y g n n/2)
    rw [gn]
    simp only [metricJet_apply _ p hy,map_smul,real_inner_smul_left,
      smul_apply,real_inner_smul_right]
    have eq := jet n
    rw [metricJet_apply _ p hy] at eq
    linarith
  · change da n*B y + a y*fderiv ℝ B y n - da (Robust.flowField D y)/a y = _
    unfold Robust.metricHessDiag
    rw [← second_eq h sh.contDiffAt,christoffel_test _ p hy,lin]
    have eq := jet k
    rw [comm,gn] at db
    simp only [metricJet_apply _ p hy,second,map_smul,smul_eq_mul,
      real_inner_smul_right] at db eq ⊢
    field_simp [ay.ne']
    dsimp only [k] at db eq ⊢
    linear_combination 2*db + eq

#print axioms normal_coefficients
end EoS.R5.ConeMetric

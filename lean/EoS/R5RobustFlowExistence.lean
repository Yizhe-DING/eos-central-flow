module
public import EoS.R5ConeDriftFields
import Mathlib.Analysis.ODE.ExistUnique

/-! Regular strictly complementary points give actual positive-time arcs
for the projected gradient field with a variable metric. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Robust
open Flat (Vec)
open Set Filter
open scoped ContDiff Topology
variable {m q : ℕ}

private theorem metric_flow_tangent (D : Data m q) (y : Vec m)
    (hy : y ∈ D.flat.openSet) (hs : 0 < slope D y) :
    fderiv ℝ D.flat.s y (flowField D y) = 0 := by
  let g := metricGrad D.metric D.flat.s y
  have sq : (slope D y)^2 = pairing D.metric y g g := by
    apply Real.sq_sqrt
    change 0 ≤ pairing D.metric y g g
    by_cases hz : g = 0
    · simp [hz, pairing]
    · exact (D.metric.pos y hy _ hz).le
  rw [flowField, map_sub, map_neg, map_smul, smul_eq_mul,
    ConeMetric.grad_pair D.metric hy D.flat.s, ConeMetric.grad_pair D.metric hy D.flat.s]
  change -_ - sigma2 D y / 2 * pairing D.metric y g g = 0
  rw [← sq, sigma2, b]
  field_simp [hs.ne']
  ring

theorem exists_flow_arc (D : Data m q) (y : Vec m) (hy : y ∈ D.flat.openSet)
    (hlevel : D.flat.s y = 2) (hs : 0 < slope D y) (hc : 0 < sigma2 D y) :
    ∃ (T : ℝ) (Y : ℝ → Vec m), 0 < T ∧ Y 0 = y ∧ Flow D T Y := by
  let C : Cone.Data m q := ⟨D.flat, D.metric, fun _ _ => 0⟩
  have bpos : 0 < b D y := by
    have := (div_pos_iff_of_pos_right (sq_pos_of_pos hs)).mp hc
    linarith
  obtain ⟨sa, sb, sF, _⟩ := ConeMetric.Fields.scales_smooth C ⟨hy, bpos, hs⟩
  have sc : ContinuousAt (slope D) y := sa.continuousAt
  have cs : ContinuousAt (sigma2 D) y := by
    have bcont : ContinuousAt (fun z => sigma2 D z / 2) y := sb.continuousAt
    simpa only [Pi.mul_def, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using bcont.mul (continuousAt_const (y := (2:ℝ)))
  have fs : ContDiffAt ℝ 1 (flowField D) y := sF.of_le (by simp)
  obtain ⟨Y,zero,r,hr,ode⟩ :=
    fs.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have i0 : (0:ℝ) ∈ Ioo (0-r) (0+r) := ⟨by linarith, by linarith⟩
  have yc : ContinuousAt Y 0 := (ode 0 i0).continuousAt
  have yt : Tendsto Y (𝓝 0) (𝓝 y) := zero ▸ yc
  have dom : ∀ᶠ t in 𝓝 (0:ℝ), Y t ∈ D.flat.openSet := yt (D.flat.isOpen.mem_nhds hy)
  have sl : ∀ᶠ t in 𝓝 (0:ℝ), 0 < slope D (Y t) :=
    (sc.tendsto.comp yt).eventually (eventually_gt_nhds hs)
  have comp : ∀ᶠ t in 𝓝 (0:ℝ), 0 < sigma2 D (Y t) :=
    (cs.tendsto.comp yt).eventually (eventually_gt_nhds hc)
  have interval : Ioo (0-r) (0+r) ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds i0.1 i0.2
  obtain ⟨e,he,ball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem interval (dom.and (sl.and comp)))
  let B := Metric.ball (0:ℝ) e
  have domain {t : ℝ} (ht : t ∈ B) :
      t ∈ Ioo (0-r) (0+r) ∧ Y t ∈ D.flat.openSet ∧ 0 < slope D (Y t) ∧ 0 < sigma2 D (Y t) :=
    ball ht
  have der {t : ℝ} (ht : t ∈ B) : HasDerivAt (D.flat.s ∘ Y) 0 t := by
    obtain ⟨hi,ho,hrg,_⟩ := domain ht
    have dd := (D.flat.smoothS.contDiffAt (D.flat.isOpen.mem_nhds ho)).differentiableAt (by simp)
    have H := dd.hasFDerivAt.comp_hasDerivAt t (ode t hi)
    rwa [metric_flow_tangent D (Y t) ho hrg] at H
  have hb : (0:ℝ) ∈ B := Metric.mem_ball_self he
  have level {t : ℝ} (ht : t ∈ B) : D.flat.s (Y t) = 2 := by
    have H := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (s := B) (f := D.flat.s ∘ Y) (convex_ball (0:ℝ) e).isPreconnected
      (fun z hz => (der hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (der hz).deriv) ht hb
    simpa [Function.comp_def,zero,hlevel] using H
  refine ⟨e/2,Y,by positivity,zero,?_⟩
  intro t ht
  have hit : t ∈ B := by
    change dist t 0 < e
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    linarith [ht.2]
  obtain ⟨hi,ho,hrg,hσ⟩ := domain hit
  exact ⟨ho,level hit,hrg,hσ,(ode _ hi).hasDerivWithinAt⟩

#print axioms exists_flow_arc
end EoS.R5.Robust

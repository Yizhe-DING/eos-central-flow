module

public import EoS.R5FlatStatement
import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue

public section
noncomputable section

namespace EoS.R5.Flat
open Set Filter
open scoped ContDiff Topology

variable {m q n : ℕ}

/-- The basis definition of the Cartesian gradient is the real Riesz inverse. -/
theorem grad_riesz (f : Vec n → ℝ) (x : Vec n) :
    grad f x = (InnerProductSpace.toDual ℝ (Vec n)).symm (fderiv ℝ f x) := by
  ext i
  have H := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
    (x := EuclideanSpace.single i 1) (y := fderiv ℝ f x)
  rw [EuclideanSpace.inner_single_right] at H
  simpa [grad] using H.symm

theorem grad_pairing (f : Vec n → ℝ) (x v : Vec n) :
    inner ℝ (grad f x) v = fderiv ℝ f x v := by
  rw [grad_riesz,InnerProductSpace.toDual_symm_apply]

private theorem grad_smooth_at {f : Vec n → ℝ} {x : Vec n} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ 1 (grad f) x := by
  let R := (InnerProductSpace.toDual ℝ (Vec n)).symm
  have eqn : grad f = (fun l => R l) ∘ fderiv ℝ f := funext (grad_riesz f)
  rw [eqn]
  exact R.toContinuousLinearEquiv.contDiff.contDiffAt.comp x (hf.fderiv_right (by simp))

/-- Tangency holds wherever the level is regular; complementary positivity
is only needed for selecting the physical arc. -/
theorem sharp_flow_tangent (D : Data m q) (y : Vec m) (hs : 0 < slope D y) :
    fderiv ℝ D.s y (flowField D y) = 0 := by
  rw [← grad_pairing,flowField,inner_sub_right,inner_neg_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  unfold sigma2 b slope
  change 0 < ‖grad D.s y‖ at hs
  field_simp [hs.ne']
  ring

private theorem regular_field (D : Data m q) {y : Vec m} (hy : y ∈ D.openSet)
    (hs : 0 < slope D y) :
    ContinuousAt (slope D) y ∧ ContDiffAt ℝ 1 (sigma2 D) y ∧ ContDiffAt ℝ 1 (flowField D) y := by
  have ds := grad_smooth_at (D.smoothS.contDiffAt (D.isOpen.mem_nhds hy))
  have dhV : ContDiff ℝ ∞ (hV D) := D.smoothH.comp (contDiff_id.prodMk contDiff_const)
  have dh := grad_smooth_at (dhV.contDiffAt (x := y))
  have sq : ContDiffAt ℝ 1 (fun z => slope D z ^ 2) y := by
    simpa [slope, real_inner_self_eq_norm_sq] using ds.inner ℝ ds
  have db : ContDiffAt ℝ 1 (b D) y := (ds.inner ℝ dh).neg
  have dc : ContDiffAt ℝ 1 (sigma2 D) y := (contDiffAt_const.mul db).div sq (pow_ne_zero _ hs.ne')
  exact ⟨ds.continuousAt.norm, dc, dh.neg.sub ((dc.div_const 2).smul ds)⟩

/-- No prescribed solution is needed for nonvacuity: every strictly
complementary simple threshold point has a positive-time projected flow. -/
theorem exists_flow_arc (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet)
    (hlevel : D.s y = 2) (hs : 0 < slope D y) (hc : 0 < sigma2 D y) :
    ∃ (T : ℝ) (Y : ℝ → Vec m), 0 < T ∧ Y 0 = y ∧ Flow D T Y := by
  obtain ⟨sc,cs,fs⟩ := regular_field D hy hs
  obtain ⟨Y,zero,r,hr,ode⟩ :=
    fs.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have i0 : (0:ℝ) ∈ Ioo (0-r) (0+r) := ⟨by linarith, by linarith⟩
  have yc : ContinuousAt Y 0 := (ode 0 i0).continuousAt
  have yt : Tendsto Y (𝓝 0) (𝓝 y) := zero ▸ yc
  have dom : ∀ᶠ t in 𝓝 (0:ℝ), Y t ∈ D.openSet := yt (D.isOpen.mem_nhds hy)
  have sl : ∀ᶠ t in 𝓝 (0:ℝ), 0 < slope D (Y t) :=
    (sc.tendsto.comp yt).eventually (eventually_gt_nhds hs)
  have comp : ∀ᶠ t in 𝓝 (0:ℝ), 0 < sigma2 D (Y t) :=
    (cs.continuousAt.tendsto.comp yt).eventually (eventually_gt_nhds hc)
  have interval : Ioo (0-r) (0+r) ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds i0.1 i0.2
  obtain ⟨e,he,ball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem interval (dom.and (sl.and comp)))
  let B := Metric.ball (0:ℝ) e
  have domain {t : ℝ} (ht : t ∈ B) :
      t ∈ Ioo (0-r) (0+r) ∧ Y t ∈ D.openSet ∧ 0 < slope D (Y t) ∧ 0 < sigma2 D (Y t) :=
    ball ht
  have der {t : ℝ} (ht : t ∈ B) : HasDerivAt (D.s ∘ Y) 0 t := by
    obtain ⟨hi,ho,hrg,_⟩ := domain ht
    have dd := (D.smoothS.contDiffAt (D.isOpen.mem_nhds ho)).differentiableAt (by simp)
    have H := dd.hasFDerivAt.comp_hasDerivAt t (ode t hi)
    rwa [sharp_flow_tangent D (Y t) hrg] at H
  have hb : (0:ℝ) ∈ B := Metric.mem_ball_self he
  have level {t : ℝ} (ht : t ∈ B) : D.s (Y t) = 2 := by
    have H := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (s := B) (f := D.s ∘ Y) (convex_ball (0:ℝ) e).isPreconnected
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

#print axioms grad_riesz
#print axioms grad_pairing
#print axioms sharp_flow_tangent
#print axioms exists_flow_arc

end EoS.R5.Flat

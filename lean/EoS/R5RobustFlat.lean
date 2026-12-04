module
public import EoS.R5RobustStatement

/- Target: identify the zero-error identity metric specialization, including the
   actual iterated map, action, and transported drift coefficient. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Robust
open Flat (Vec Pt)
variable {m q : ℕ}

def euclideanMetric (U : Set (Vec m)) : Metric m U where
  gram := fun _ => ContinuousLinearEquiv.refl ℝ (Vec m)
  smooth := contDiffOn_const
  symm := by intros; rfl
  pos := by
    intro y hy u hu
    change 0 < inner ℝ u u
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu)

theorem zero_admissible (D : Flat.Data m q) : Admissible D (fun _ _ => 0) := by
  intro y hy
  refine ⟨D.openSet,D.isOpen,hy,Set.Subset.rfl,1,1,zero_lt_one,zero_lt_one,
    fun _ => 0,contDiffOn_const,?_⟩
  intro v hv ξ hξ ε he hsmall
  simp only [Prod.fst_zero,Prod.snd_zero,zero_apply,
    norm_zero,inner_zero_right,abs_zero,Flat.perp,zero_smul,sub_zero,one_mul]
  have positive : 0 ≤ ε + ‖ξ‖^2 := by positivity
  exact ⟨positive,sq_nonneg _,sq_nonneg _,mul_nonneg positive (Real.sqrt_nonneg _)⟩

/-- Embeds every frozen flat data set, with the original Euclidean gradient step. -/
def ofFlat (D : Flat.Data m q) : Data m q where
  flat := D
  metric := euclideanMetric D.openSet
  remainder := fun _ _ => 0
  admissible := zero_admissible D

@[simp] theorem ofFlat_flat (D : Flat.Data m q) : (ofFlat D).flat = D := rfl

@[simp] theorem ofFlat_slope (D : Flat.Data m q) (y : Vec m) :
    slope (ofFlat D) y = Flat.slope D y := by
  change Real.sqrt (inner ℝ (Flat.grad D.s y) (Flat.grad D.s y)) = ‖Flat.grad D.s y‖
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

@[simp] theorem ofFlat_b (D : Flat.Data m q) (y : Vec m) : b (ofFlat D) y = Flat.b D y := rfl

@[simp] theorem ofFlat_sigma2 (D : Flat.Data m q) (y : Vec m) :
    sigma2 (ofFlat D) y = Flat.sigma2 D y := by simp [sigma2,Flat.sigma2]

@[simp] theorem ofFlat_flowField (D : Flat.Data m q) (y : Vec m) :
    flowField (ofFlat D) y = Flat.flowField D y := by
  simp only [flowField,Flat.flowField,ofFlat_sigma2]; rfl

@[simp] theorem ofFlat_flow (D : Flat.Data m q) (T : ℝ) (Y : ℝ → Vec m) :
    Flow (ofFlat D) T Y ↔ Flat.Flow D T Y := by simp only [Flow,Flat.Flow,ofFlat_flat,
      ofFlat_slope,ofFlat_sigma2,ofFlat_flowField]

private theorem grad_const (c : ℝ) (y : Vec m) : Flat.grad (fun _ => c) y = 0 := by
  ext i
  simp [Flat.grad]

private theorem christoffel_euclidean (U : Set (Vec m)) (y u : Vec m) :
    christoffelDiag (euclideanMetric U) y u = 0 := by
  change fderiv ℝ (fun _ : Vec m => u) y u -
     (1/2 : ℝ) • Flat.grad (fun _ => inner ℝ u u) y = 0
  simp [grad_const]

private theorem hess_euclidean (U : Set (Vec m)) (f : Vec m → ℝ) (y u : Vec m) :
    metricHessDiag (euclideanMetric U) f y u = Flat.hess f y u u := by
  simp [metricHessDiag,christoffel_euclidean]

@[simp] theorem ofFlat_kappa (D : Flat.Data m q) (y : Vec m) :
    kappa (ofFlat D) y = Flat.kappa D y := by
  simp only [kappa, Flat.kappa, ofFlat_slope, ofFlat_sigma2, ofFlat_flat, ofFlat_flowField]
  change _ * (_ - metricHessDiag (euclideanMetric D.openSet) _ _ _ / 2 + _ - _) -
      metricHessDiag (euclideanMetric D.openSet) _ _ _ + _ = _
  rw [hess_euclidean, hess_euclidean]
  rfl

@[simp] theorem ofFlat_action (D : Flat.Data m q) (ε : ℝ) (p : Pt m q) :
    action (ofFlat D) ε p = Flat.action D ε p := by simp only [action,Flat.action,
      ofFlat_b,ofFlat_slope,ofFlat_flat]

@[simp] theorem ofFlat_step (D : Flat.Data m q) (ε : ℝ) : step (ofFlat D) ε = Flat.gd D ε := by
  funext p
  simp only [step,ofFlat,euclideanMetric,metricGrad,Flat.gd,Prod.fst_zero,Prod.snd_zero,
    add_zero,ContinuousLinearEquiv.refl_symm,ContinuousLinearEquiv.refl_apply]

/-- The robust conclusions imply exactly the three frozen flat conclusions. -/
theorem flat_of_core (core : CoreStatement) :
    Flat.TrackingBoundedStatement ∧ Flat.DriftStatement ∧ Flat.CovarianceStatement := by
  refine ⟨?_,?_,?_⟩
  · intro m q hm D T Y hT flow
    simpa only [ofFlat_flat,ofFlat_step] using
      core.1 m q hm (ofFlat D) T Y hT ((ofFlat_flow D T Y).2 flow)
  · intro m q hm D T Y hT flow
    simpa only [ofFlat_flat,ofFlat_step,ofFlat_action,ofFlat_kappa] using
      core.2.1 m q hm (ofFlat D) T Y hT ((ofFlat_flow D T Y).2 flow)
  · intro m q hm D T Y hT flow
    simpa only [ofFlat_flat,ofFlat_step,ofFlat_sigma2] using
      core.2.2 m q hm (ofFlat D) T Y hT ((ofFlat_flow D T Y).2 flow)

#print axioms flat_of_core
end EoS.R5.Robust


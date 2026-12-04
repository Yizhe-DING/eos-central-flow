module
public import EoS.R5ConeStatement
public import EoS.R5FlatCovarianceTube

/- Target: local metric coefficient bounds and compact flow control for the
   normal covariance. Progress: proofs below. Next: use the finite-window law. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Covariance
open Set Filter Metric
open Flat (Vec Pt)
open scoped ContDiff Topology
variable {m q : ℕ}

/-- The tube contains every base point within a fixed positive radius of the
compact reference arc. The return set lies inside the spectral domain. -/
theorem compact_tube (D : Data m q) {T : ℝ} {Y : ℝ → Vec m} (flow : Flow D T Y) :
    ∃ K : Set (Vec m), IsCompact K ∧ K ⊆ D.flat.openSet ∧ ∃ R : ℝ, 0 < R ∧
      ∀ t ∈ Icc 0 T, ∀ y : Vec m, ‖y-Y t‖ ≤ R → y ∈ K := by
  let S := Y '' Icc 0 T
  have Yc : ContinuousOn Y (Icc 0 T) := fun t ht => (flow t ht).2.2.2.2.continuousWithinAt
  have hS : IsCompact S := isCompact_Icc.image_of_continuousOn Yc
  have safe : S ⊆ D.flat.openSet := by rintro _ ⟨t,ht,rfl⟩; exact (flow t ht).1
  obtain ⟨r,hr,inD⟩ := hS.exists_cthickening_subset_open D.flat.isOpen safe
  refine ⟨cthickening r S,hS.cthickening,inD,r,hr,?_⟩
  intro t ht y hy
  exact mem_cthickening_of_dist_le y (Y t) r S (mem_image_of_mem _ ht) (by rwa [dist_eq_norm])

private theorem smooth_grad {f : Vec m → ℝ} {y : Vec m} (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (Flat.grad f) y := by
  rw [show Flat.grad f = (InnerProductSpace.toDual ℝ _).symm ∘ fderiv ℝ f from funext (Flat.grad_riesz f)]
  exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
    (hf.fderiv_right (by simp))

private theorem inverse_smooth (D : Cone.Data m q) : ContDiffOn ℝ ∞
    (fun y => (D.metric.gram y).symm.toContinuousLinearMap) D.flat.openSet := by
  intro y hy
  have inv := ContinuousLinearMap.isInvertible_equiv (f:=D.metric.gram y)
  have eqn : (fun y => (D.metric.gram y).symm.toContinuousLinearMap) =
      fun y => (D.metric.gram y).toContinuousLinearMap.inverse :=
    funext (fun z => (ContinuousLinearMap.inverse_equiv _).symm)
  rw [eqn]
  exact (inv.contDiffAt_map_inverse (𝕜:=ℝ) (n:=∞)).comp_contDiffWithinAt y (D.metric.smooth y hy)

private theorem fields (D : Data m q) (y : Vec m) (hy : y ∈ D.flat.openSet) :
    ContDiffAt ℝ ∞ (Robust.b (reference D)) y ∧
    ContDiffAt ℝ ∞ (fun w => (Robust.slope (reference D) w)^2) y ∧
    (0 < Robust.slope (reference D) y → ContinuousAt (Robust.flowField (reference D)) y) := by
  let s := D.flat.s
  let h := Flat.hV D.flat
  have smh : ContDiff ℝ ∞ h := D.flat.smoothH.comp (contDiff_id.prodMk contDiff_const)
  have ss := smooth_grad ((D.flat.smoothS y hy).contDiffAt (D.flat.isOpen.mem_nhds hy))
  have sh := smooth_grad (smh.contDiffAt (x:=y))
  have inv := ((inverse_smooth D) y hy).contDiffAt (D.flat.isOpen.mem_nhds hy)
  have ds : ContDiffAt ℝ ∞ (Robust.metricGrad D.metric s) y := inv.clm_apply ss
  have dh : ContDiffAt ℝ ∞ (Robust.metricGrad D.metric h) y := inv.clm_apply sh
  have gram := (D.metric.smooth y hy).contDiffAt (D.flat.isOpen.mem_nhds hy)
  let d (z : Vec m) := Robust.pairing D.metric z (Robust.metricGrad D.metric s z) (Robust.metricGrad D.metric s z)
  have dreg : ContDiffAt ℝ ∞ d y := ds.inner ℝ (gram.clm_apply ds)
  have eqd : (fun z => (Robust.slope (reference D) z)^2) =ᶠ[𝓝 y] d := by
    filter_upwards [D.flat.isOpen.mem_nhds hy] with z hz
    change (Real.sqrt (d z))^2 = d z
    apply Real.sq_sqrt
    by_cases zero : Robust.metricGrad D.metric s z = 0
    · simp [d,zero,Robust.pairing]
    · exact (D.metric.pos z hz _ zero).le
  have sd := dreg.congr_of_eventuallyEq eqd
  have sb : ContDiffAt ℝ ∞ (Robust.b (reference D)) y := (ds.inner ℝ (gram.clm_apply dh)).neg
  refine ⟨sb,sd,fun hp => ?_⟩
  have sg : ContDiffAt ℝ ∞ (Robust.sigma2 (reference D)) y :=
    (contDiffAt_const.mul sb).div sd (pow_ne_zero _ hp.ne')
  exact (dh.neg.sub ((sg.div_const 2).smul ds)).continuousAt

private theorem compact_lip {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Vec m → Z} {K : Set (Vec m)} (hk : IsCompact K) (hf : ∀ y ∈ K, ContDiffAt ℝ ∞ f y) :
    ∃ L, LipschitzOnWith L f K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  intro x hx
  obtain ⟨L,V,mem,lip⟩ := ((hf x hx).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  exact ⟨L,V,mem_nhdsWithin_of_mem_nhds mem,lip⟩

/-- The same Lipschitz bound controls the sharpness, feedback, squared slope,
and sign-independent spectral projector between arbitrary points in the tube. -/
theorem coefficient_bounds (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ D.flat.openSet) :
    ∃ H : NNReal, LipschitzOnWith H D.flat.s K ∧ LipschitzOnWith H (Robust.b (reference D)) K ∧
      LipschitzOnWith H (fun y => (Robust.slope (reference D) y)^2) K ∧ LipschitzOnWith H (Flat.Spectrum.topProjector D.flat) K := by
  obtain ⟨S,hS,_,_,hP⟩ := Flat.Covariance.coefficient_bounds D.flat hk sub
  obtain ⟨B,hB⟩ := compact_lip hk (fun y hy => (fields D y (sub hy)).1)
  obtain ⟨J,hJ⟩ := compact_lip hk (fun y hy => (fields D y (sub hy)).2.1)
  refine ⟨max S (max B J),hS.weaken ?_,hB.weaken ?_,hJ.weaken ?_,hP.weaken ?_⟩ <;> simp

/-- Flow speed is bounded on the closed interval, including at the endpoints;
the strictly positive squared slope has one common lower bound. -/
theorem flow_bounds (D : Data m q) {T : ℝ} {Y : ℝ → Vec m} (hT : 0 ≤ T) (flow : Flow D T Y) :
    ∃ (V : NNReal) (c : ℝ), 0 < c ∧ LipschitzOnWith V Y (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, c ≤ (Robust.slope (reference D) (Y t))^2 := by
  let I := Icc 0 T
  have yc : ContinuousOn Y I := fun t ht => (flow t ht).2.2.2.2.continuousWithinAt
  have vf : ContinuousOn (fun t => Robust.flowField (reference D) (Y t)) I := fun t ht =>
    ((fields D _ (flow t ht).1).2.2 (flow t ht).2.2.1).comp_continuousWithinAt (yc t ht)
  obtain ⟨V,hV⟩ := isCompact_Icc.bddAbove_image vf.norm
  let H : NNReal := ⟨max 0 V,le_max_left _ _⟩
  have lip : LipschitzOnWith H Y I := (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun t ht => (flow t ht).2.2.2.2) (fun t ht => show ‖Robust.flowField (reference D) (Y t)‖ ≤ max 0 V from
      (hV (mem_image_of_mem _ ht)).trans (le_max_right _ _))
  have dc : ContinuousOn (fun t => (Robust.slope (reference D) (Y t))^2) I := fun t ht =>
    ((fields D _ (flow t ht).1).2.1.continuousAt).comp_continuousWithinAt (yc t ht)
  obtain ⟨t,ht,minimal⟩ := isCompact_Icc.exists_isMinOn ⟨0,left_mem_Icc.mpr hT⟩ dc
  exact ⟨H,_,sq_pos_of_pos (flow t ht).2.2.1,lip,fun s hs => minimal hs⟩

#print axioms compact_tube
#print axioms coefficient_bounds
#print axioms flow_bounds
end EoS.R5.Cone.Covariance

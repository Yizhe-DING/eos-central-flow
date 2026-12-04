module
public import EoS.R5FlatProjector
public import EoS.R5FlatFlow
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Covariance
open Set Filter Metric
open scoped ContDiff Topology
variable {m q : ℕ}

abbrev orbit (D : Data m q) (ε : ℝ) (p : Pt m q) (j : ℕ) := (gd D ε)^[j] p

theorem bounded_tracking (track : TrackingStatement) (hm : 1 ≤ m) (D : Data m q) {T : ℝ}
    {Y : ℝ → Vec m} (hT : 0 ≤ T) (flow : Flow D T Y) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ ε E p, 0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M →
      Entry D B ε E (Y 0) p → ∀ j : ℕ, j*ε ≤ T →
      ‖(orbit D ε p j).1-Y (j*ε)‖ + ‖(orbit D ε p j).2‖ ≤ A*Real.sqrt ε := by
  obtain ⟨C,μ,hC,hμ,concl⟩ := track m q hm D T Y hT flow B 1 hB (by norm_num) (by norm_num)
  refine ⟨C*Real.sqrt (1+M),min μ (Real.exp (-M)),by positivity,lt_min hμ (Real.exp_pos _),?_⟩
  intro ε E p he hsmall hE hEM entry j hj
  have log := Real.log_le_log he ((le_min_iff.mp hsmall).2)
  rw [Real.log_exp] at log
  have energy : E ≤ 1*Real.log (1/ε) := by rw [Real.log_div one_ne_zero he.ne',Real.log_one]; linarith
  have H := (concl ε E p he (le_min_iff.mp hsmall).1 hE energy entry j hj).2
  rw [Real.sqrt_mul he.le] at H
  calc
    _ ≤ C*(Real.sqrt ε*Real.sqrt (1+E)) := H
    _ ≤ C*(Real.sqrt ε*Real.sqrt (1+M)) := by gcongr
    _ = _ := by ring

/-- The tube contains every base point within a fixed positive radius of the
compact reference arc. The return set lies inside the spectral domain. -/
theorem compact_tube (D : Data m q) {T : ℝ} {Y : ℝ → Vec m} (flow : Flow D T Y) :
    ∃ K : Set (Vec m), IsCompact K ∧ K ⊆ D.openSet ∧ ∃ R : ℝ, 0 < R ∧
      ∀ t ∈ Icc 0 T, ∀ y : Vec m, ‖y-Y t‖ ≤ R → y ∈ K := by
  let S := Y '' Icc 0 T
  have Yc : ContinuousOn Y (Icc 0 T) := fun t ht => (flow t ht).2.2.2.2.continuousWithinAt
  have hS : IsCompact S := isCompact_Icc.image_of_continuousOn Yc
  have safe : S ⊆ D.openSet := by rintro _ ⟨t,ht,rfl⟩; exact (flow t ht).1
  obtain ⟨r,hr,inD⟩ := hS.exists_cthickening_subset_open D.isOpen safe
  refine ⟨cthickening r S,hS.cthickening,inD,r,hr,?_⟩
  intro t ht y hy
  exact mem_cthickening_of_dist_le y (Y t) r S (mem_image_of_mem _ ht) (by rwa [dist_eq_norm])

private theorem smooth_grad {f : Vec m → ℝ} {y : Vec m} (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (grad f) y := by
  rw [show grad f = (InnerProductSpace.toDual ℝ _).symm ∘ fderiv ℝ f from funext (grad_riesz f)]
  exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
    (hf.fderiv_right (by simp))

private theorem fields (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    ContDiffAt ℝ ∞ (b D) y ∧ ContDiffAt ℝ ∞ (fun w => (slope D w)^2) y ∧
      (0 < slope D y → ContinuousAt (flowField D) y) := by
  have ds := smooth_grad ((D.smoothS y hy).contDiffAt (D.isOpen.mem_nhds hy))
  have hv : ContDiff ℝ ∞ (hV D) := D.smoothH.comp (contDiff_id.prodMk contDiff_const)
  have dh := smooth_grad (hv.contDiffAt (x:=y))
  have sd : ContDiffAt ℝ ∞ (fun w => (slope D w)^2) y := by
    simpa [slope] using (ds.inner ℝ ds)
  have sb : ContDiffAt ℝ ∞ (b D) y := (ds.inner ℝ dh).neg
  refine ⟨sb,sd,fun hp => ?_⟩
  have sg : ContDiffAt ℝ ∞ (sigma2 D) y := (contDiffAt_const.mul sb).div sd (pow_ne_zero _ hp.ne')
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
theorem coefficient_bounds (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ D.openSet) :
    ∃ H : NNReal, LipschitzOnWith H D.s K ∧ LipschitzOnWith H (b D) K ∧
      LipschitzOnWith H (fun y => (slope D y)^2) K ∧ LipschitzOnWith H (Spectrum.topProjector D) K := by
  obtain ⟨S,hS⟩ := compact_lip hk (fun y hy => (D.smoothS y (sub hy)).contDiffAt (D.isOpen.mem_nhds (sub hy)))
  obtain ⟨B,hB⟩ := compact_lip hk (fun y hy => (fields D y (sub hy)).1)
  obtain ⟨J,hJ⟩ := compact_lip hk (fun y hy => (fields D y (sub hy)).2.1)
  obtain ⟨P,hP⟩ := compact_lip hk (fun y hy => (Spectrum.topProjector_smooth D y (sub hy)).contDiffAt (D.isOpen.mem_nhds (sub hy)))
  refine ⟨max (max S B) (max J P),hS.weaken ?_,hB.weaken ?_,hJ.weaken ?_,hP.weaken ?_⟩ <;> simp

/-- Flow speed is bounded on the closed interval, including at the endpoints;
the strictly positive squared slope has one common lower bound. -/
theorem flow_bounds (D : Data m q) {T : ℝ} {Y : ℝ → Vec m} (hT : 0 ≤ T) (flow : Flow D T Y) :
    ∃ (V : NNReal) (c : ℝ), 0 < c ∧ LipschitzOnWith V Y (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, c ≤ (slope D (Y t))^2 := by
  let I := Icc 0 T
  have yc : ContinuousOn Y I := fun t ht => (flow t ht).2.2.2.2.continuousWithinAt
  have vf : ContinuousOn (fun t => flowField D (Y t)) I := fun t ht =>
    ((fields D _ (flow t ht).1).2.2 (flow t ht).2.2.1).comp_continuousWithinAt (yc t ht)
  obtain ⟨V,hV⟩ := isCompact_Icc.bddAbove_image vf.norm
  let H : NNReal := ⟨max 0 V,le_max_left _ _⟩
  have lip : LipschitzOnWith H Y I := (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun t ht => (flow t ht).2.2.2.2) (fun t ht => show ‖flowField D (Y t)‖ ≤ max 0 V from
      (hV (mem_image_of_mem _ ht)).trans (le_max_right _ _))
  have dc : ContinuousOn (fun t => (slope D (Y t))^2) I := fun t ht =>
    ((fields D _ (flow t ht).1).2.1.continuousAt).comp_continuousWithinAt (yc t ht)
  obtain ⟨t,ht,minimal⟩ := isCompact_Icc.exists_isMinOn ⟨0,left_mem_Icc.mpr hT⟩ dc
  exact ⟨H,_,sq_pos_of_pos (flow t ht).2.2.1,lip,fun s hs => minimal hs⟩

#print axioms bounded_tracking
#print axioms compact_tube
#print axioms coefficient_bounds
#print axioms flow_bounds
end EoS.R5.Flat.Covariance

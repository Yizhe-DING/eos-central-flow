module
public import EoS.R5FermiPatchPrefix
public import EoS.R5ConeDriftFields

/-! R5-04. Target: compare the full ambient covariance target at different
reference times and control long windows. Progress: transport the smooth
spectral projector through the given orthonormal frame. Next: combine with
the short-window estimates from an extended chart segment. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.Patch
open Flat (Vec Pt)
open Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
variable {m q d : ℕ}

def covarianceOp (D : Data m q d) (y : Vec m) : Vec d →L[ℝ] Vec d :=
  let N := (D.frame y).toContinuousLinearMap
  Cone.sigma2 (asCone D) y • N.comp ((Flat.Spectrum.topProjector D.flat y).comp N.adjoint)

private theorem operator_target (D : Data m q d) (y : Vec m) (u w : Vec d) :
    inner ℝ u (covarianceOp D y w) = Rescale.target D y u w := by
  let N := (D.frame y).toContinuousLinearMap
  let v := D.flat.v y
  change inner ℝ u (Cone.sigma2 (asCone D) y • N ((Flat.Spectrum.topProjector D.flat y) (N.adjoint w))) =
    Cone.sigma2 (asCone D) y * inner ℝ u (N v) * inner ℝ w (N v)
  rw [Flat.Spectrum.topProjector_apply,ContinuousLinearMap.adjoint_inner_right,map_smul,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm (N (D.flat.v y)) w]
  dsimp only [v]
  ring

private theorem op_reg (D : Data m q d) {y : Vec m} (hy : y ∈ Cone.Confinement.regular (asCone D)) :
    ContDiffAt ℝ ∞ (covarianceOp D) y := by
  have B := (ConeMetric.Fields.scales_smooth (asCone D) hy).2.1
  have s : ContDiffAt ℝ ∞ (Cone.sigma2 (asCone D)) y := by
    have eq : Cone.sigma2 (asCone D) = fun z => 2 * ConeMetric.Fields.b (asCone D) z := by
      funext z; unfold ConeMetric.Fields.b; ring
    rw [eq]
    exact contDiffAt_const.mul B
  have nh := D.flat.isOpen.mem_nhds hy.1
  have F := D.frame_smooth.contDiffAt nh
  have P := (Flat.Spectrum.topProjector_smooth D.flat).contDiffAt nh
  let adj : (Vec (q+1) →L[ℝ] Vec d) →L[ℝ] Vec d →L[ℝ] Vec (q+1) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact s.smul (F.clm_comp (P.clm_comp (adj.contDiff.contDiffAt.comp y F)))

private theorem test_norm (A : Vec d →L[ℝ] Vec d) {u w : Vec d} (hu : ‖u‖≤1) (hw : ‖w‖≤1) :
    |inner ℝ u (A w)|≤‖A‖ := by
  calc _ ≤ ‖u‖*‖A w‖ := abs_real_inner_le_norm ..
       _ ≤ ‖A w‖ := mul_le_of_le_one_left (norm_nonneg _) hu
       _ ≤ ‖A‖*‖w‖ := A.le_opNorm _
       _ ≤ ‖A‖ := mul_le_of_le_one_right (norm_nonneg _) hw

/-- Uniform in both ambient test vectors, including across orientation
changes of the original critical representative. -/
theorem target_on_arc (D : Data m q d) {Y : ℝ → Vec m} {T : ℝ} (hT : 0≤T) (flow : Cone.Flow (asCone D) T Y) :
    ∃ C : ℝ, 0<C ∧ ∀ u w : Vec d, ‖u‖≤1 → ‖w‖≤1 →
      (∀ t∈Icc 0 T, |Rescale.target D (Y t) u w|≤C) ∧
      ∀ s∈Icc 0 T, ∀ t∈Icc 0 T, |Rescale.target D (Y s) u w-Rescale.target D (Y t) u w| ≤ C*|s-t| := by
  obtain ⟨K,hK,sub,r,hr,tube⟩ := Cone.Confinement.regular_tube _ flow
  obtain ⟨V,_,_,lipY,_⟩ := Cone.Covariance.flow_bounds _ hT flow
  have inK (t : ℝ) (ht : t∈Icc 0 T) := tube t ht (Y t) (by simpa using hr.le)
  obtain ⟨J,bound⟩ := hK.exists_bound_of_continuousOn (fun y hy => (op_reg D (sub hy)).continuousAt.continuousWithinAt)
  have loc : LocallyLipschitzOn K (covarianceOp D) := by
    intro y hy
    obtain ⟨L,V,mem,lip⟩ := ((op_reg D (sub hy)).of_le (by simp : (1:WithTop ℕ∞)≤∞)).exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds mem,lip⟩
  obtain ⟨L,lip⟩ := loc.exists_lipschitzOnWith_of_compact hK
  let C := max 1 (max J ((L:ℝ)*V))
  have Jle : J≤C := (le_max_left ..).trans (le_max_right ..)
  have LVle : (L:ℝ)*V≤C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro u w hu hw
  constructor
  · intro t ht
    rw [←operator_target]
    exact (test_norm _ hu hw).trans ((bound _ (inK _ ht)).trans Jle)
  · intro s hs t ht
    rw [←operator_target,←operator_target,←inner_sub_right]
    have cmp := test_norm (covarianceOp D (Y s)-covarianceOp D (Y t)) hu hw
    have y := lipY.norm_sub_le hs ht
    rw [Real.norm_eq_abs] at y
    have z := (lip.norm_sub_le (inK s hs) (inK t ht)).trans (mul_le_mul_of_nonneg_left y L.coe_nonneg)
    exact (cmp.trans z).trans ((mul_assoc (L:ℝ) V _).symm.le.trans (mul_le_mul_of_nonneg_right LVle (abs_nonneg _)))

theorem long_window (D : Data m q d) {Y : ℝ → Vec m} {T B M τ : ℝ} (hT : 0≤T)
    (flow : Cone.Flow (asCone D) T Y) (pre : Through D Y T B M) (hτ : 0<τ) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ ε E p, 0<ε → ε≤μ → 0≤E → E≤M →
      p∈D.chart.source → Flat.Entry D.flat B ε E (Y 0) p → ∀ k L : ℕ, 0<L → ((k+L:ℕ):ℝ)*ε≤T →
      τ≤L*ε → ∀ u w : Vec d, ‖u‖≤1 → ‖w‖≤1 →
        |Rescale.moment D ε p k L u w/(L*ε)-Rescale.target D (Y (k*ε)) u w| ≤
          C*(Real.sqrt ε + 1/(L*Real.sqrt ε) + L*ε) := by
  obtain ⟨A,μ,hA,hμ,law⟩ := pre
  obtain ⟨J,hJ,targ⟩ := target_on_arc D hT flow
  let C := (A^2+J)/τ
  have cp : 0<C := by dsimp [C]; positivity
  refine ⟨C,μ,cp,hμ,?_⟩
  intro ε E p he sm hE eM src entry k L hL endT len u w hu hw
  have bound (j : ℕ) (hj : j≤L) : ((k+j:ℕ):ℝ)*ε∈Icc 0 T :=
    ⟨by positivity,(mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hj k) he.le).trans endT⟩
  let n (j : ℕ) := displacement D (orbit D ε p (k+j))
  have bn (j : ℕ) (hj : j<L) : ‖n j‖≤A*Real.sqrt ε := by
    have state := law ε E p he sm hE eM src entry (k+j) (bound j hj.le).2
    have h := displacement_eq D (D.chart.map_target state.inside)
    rw [D.chart.right_inv state.inside] at h
    change ‖displacement D (orbit D ε p (k+j))‖ ≤ _
    rw [h,LinearIsometry.norm_map]
    exact state.normal
  have one (j : ℕ) (hj : j∈Finset.range L) : |inner ℝ u (n j)*inner ℝ w (n j)|≤A^2*ε := by
    have nd := bn j (Finset.mem_range.mp hj)
    have size (a : Vec d) (ha : ‖a‖≤1) :=
      (abs_real_inner_le_norm a (n j)).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans nd)
    rw [abs_mul]
    exact (mul_le_mul (size u hu) (size w hw) (abs_nonneg _) ((abs_nonneg _).trans (size u hu))).trans_eq
      (by rw [←sq, mul_pow, Real.sq_sqrt he.le])
  have total : |Rescale.moment D ε p k L u w| ≤ L*(A^2*ε) :=
    (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum one).trans_eq (by simp))
  have lp : 0<(L:ℝ) := by exact_mod_cast hL
  have mn : |Rescale.moment D ε p k L u w/(L*ε)| ≤ A^2 := by
    rw [abs_div,abs_of_pos (mul_pos lp he),div_le_iff₀ (mul_pos lp he)]
    exact total.trans_eq (by ring)
  have start : (k:ℝ)*ε∈Icc 0 T := by simpa using bound 0 (Nat.zero_le _)
  have z := (abs_sub _ _).trans (add_le_add mn ((targ u w hu hw).1 _ start))
  have pay : A^2+J=C*τ := by dsimp [C]; field_simp
  rw [pay] at z
  exact z.trans (mul_le_mul_of_nonneg_left (len.trans (by linarith [Real.sqrt_nonneg ε,show 0≤1/((L:ℝ)*Real.sqrt ε) by positivity])) cp.le)

#print axioms target_on_arc
#print axioms long_window
end EoS.R5.FermiCore.Patch

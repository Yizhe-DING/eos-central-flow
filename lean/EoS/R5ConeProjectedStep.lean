module
public import EoS.R5ConeActionConfinement
public import EoS.R5ConeSharpStep
public import EoS.R5ConeActualNormal

/-! Goal: eliminate the oscillating normal intensity from the actual base
step in a variable metric. Progress: regularity and a uniform cubic defect.
Next: track the projected base against the central flow. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Position
open Flat (Vec Pt)
open Set
open scoped ContDiff
variable {m q : ℕ}

def transverse (D : Data m q) (y : Vec m) :=
  ((Robust.slope (reference D) y)^2)⁻¹ • Robust.metricGrad D.metric D.flat.s y

def corrected (D : Data m q) (y : Vec m) := y - (D.flat.s y-2) • transverse D y

theorem corrected_identity (D : Data m q) (y z : Vec m) (ε intensity : ℝ)
    (ha : 0 < Robust.slope (reference D) y) :
    let d := (Robust.slope (reference D) y)^2
    let e := z-y+ε • Robust.metricGrad D.metric (Flat.hV D.flat) y+
      (intensity/2) • Robust.metricGrad D.metric D.flat.s y
    let f := D.flat.s z-D.flat.s y-ε*Robust.b (reference D) y+d*intensity/2
    corrected D z-corrected D y-ε • Robust.flowField (reference D) y =
      e-f • transverse D y-(D.flat.s z-2) • (transverse D z-transverse D y) := by
  dsimp only
  simp only [corrected,Robust.flowField,Robust.sigma2,smul_sub,smul_neg,smul_smul,sub_smul]
  simp only [transverse,smul_smul]
  simp only [reference] at *
  match_scalars <;> field_simp [ha.ne']
  ring

private theorem local_fields (D : Data m q) {y : Vec m} (hy : y∈Confinement.regular D) :
    ContDiffAt ℝ ∞ (transverse D) y ∧ ContDiffAt ℝ ∞ (Robust.flowField (reference D)) y := by
  have smh : ContDiff ℝ ∞ (Flat.hV D.flat) := D.flat.smoothH.comp (contDiff_id.prodMk contDiff_const)
  have ss := ConeMetric.smooth_grad D.metric D.flat.isOpen hy.1
    ((D.flat.smoothS y hy.1).contDiffAt (D.flat.isOpen.mem_nhds hy.1))
  have sh := ConeMetric.smooth_grad D.metric D.flat.isOpen hy.1 smh.contDiffAt
  have sg := (D.metric.smooth y hy.1).contDiffAt (D.flat.isOpen.mem_nhds hy.1)
  have sb : ContDiffAt ℝ ∞ (Robust.b (reference D)) y := (ss.inner ℝ (sg.clm_apply sh)).neg
  have den := ss.inner ℝ (sg.clm_apply ss)
  have sn : ContDiffAt ℝ ∞ (Robust.slope (reference D)) y := den.sqrt (by
    intro h
    have := hy.2.2
    change 0<Real.sqrt (inner ℝ (Robust.metricGrad D.metric D.flat.s y)
      ((D.metric.gram y).toContinuousLinearMap (Robust.metricGrad D.metric D.flat.s y))) at this
    rw [h,Real.sqrt_zero] at this
    exact (lt_irrefl _ this))
  have ds := sn.pow 2
  have nz := (sq_pos_of_pos hy.2.2).ne'
  exact ⟨(ds.inv nz).smul ss,sh.neg.sub ((((contDiffAt_const.mul sb).div ds nz).div_const 2).smul ss)⟩

theorem field_bounds (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ Confinement.regular D) :
    ∃ (L : NNReal) (M : ℝ), 0<M ∧ LipschitzOnWith L (transverse D) K ∧
      LipschitzOnWith L (Robust.flowField (reference D)) K ∧ ∀ y∈K, ‖transverse D y‖ ≤ M := by
  have lip {f : Vec m → Vec m} (hf : ∀ y∈K, ContDiffAt ℝ ∞ f y) :
      ∃ L, LipschitzOnWith L f K := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
    intro y hy
    obtain ⟨L,V,mem,hl⟩ := ((hf y hy).of_le (by simp : (1:WithTop ℕ∞)≤∞)).exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds mem,hl⟩
  obtain ⟨A,hA⟩ := lip (fun _ hy => (local_fields D (sub hy)).1)
  obtain ⟨B,hB⟩ := lip (fun _ hy => (local_fields D (sub hy)).2)
  obtain ⟨M,hm⟩ := hk.bddAbove_image hA.continuousOn.norm
  exact ⟨max A B,max 1 M,zero_lt_one.trans_le (le_max_left ..),hA.weaken (le_max_left ..),
    hB.weaken (le_max_right ..),fun y hy => (hm (mem_image_of_mem _ hy)).trans (le_max_right ..)⟩

/-- At the actual output, cancellation of the scalar sharpness law leaves
a cubic defect. The terminal sharpness and both base memberships are exactly
the quantities available in a controlled prefix. -/
theorem projected_step {mode : FiberBound} (D : Data m q) (adm : AdmissibleFor mode D.flat D.remainder)
    {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ Confinement.regular D) {A : ℝ} (hA : 0≤A) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ δ y ξ, 0<δ → δ≤μ → y∈K →
      ‖ξ‖≤A*δ → ‖Flat.perp D.flat y ξ‖≤A*δ^2 →
      let z := (step D (δ^2) (y,ξ)).1
      z∈K → |D.flat.s z-2|≤A*δ →
      ‖corrected D z-corrected D y-δ^2 • Robust.flowField (reference D) y‖ ≤ C*δ^3 := by
  have safe : K ⊆ D.flat.openSet := fun _ h => (sub h).1
  obtain ⟨C,c,hC,hc,tan⟩ := tangent_step D adm hk safe hA
  obtain ⟨J,b,hJ,hb,sharp⟩ := sharp_increment D adm hk safe hA
  obtain ⟨V,s,hV,hs,move⟩ := Slaving.actual_expansion D adm hk safe hA
  obtain ⟨L,M,hM,lip,_,bound⟩ := field_bounds D hk sub
  have cp : 0<C := by linarith
  have jp : 0<J := by linarith
  refine ⟨C+J*M+A*(L:ℝ)*V,min c (min b s),by positivity,by positivity,?_⟩
  intro δ y ξ hd ht hy nx nw z hz pz
  let x := inner ℝ (D.flat.v y) ξ
  let a := x/δ
  let w := (δ^2)⁻¹ • Flat.perp D.flat y ξ
  have ha : |a| ≤ A := by
    rw [show |a| = |x|/δ by simp [a,abs_div,abs_of_pos hd]]
    exact (div_le_iff₀ hd).mpr ((abs_real_inner_le_norm ..).trans
      (by simpa [D.flat.unit y (safe hy)] using nx))
  have hw : ‖w‖ ≤ A := by
    rw [show ‖w‖ = ‖Flat.perp D.flat y ξ‖/(δ^2) by
      simp [w,norm_smul,Real.norm_eq_abs,div_eq_inv_mul]]
    exact (div_le_iff₀ (sq_pos_of_pos hd)).mpr nw
  have ax : δ*a=x := by dsimp [a]; field_simp
  have rep : δ • (a • D.flat.v y)+δ^2 • w=ξ := by
    rw [smul_smul,ax,show δ^2 • w = Flat.perp D.flat y ξ by simp [w,smul_smul,hd.ne']]
    dsimp [Flat.perp,x]; abel
  have tanE := tan δ y a w hd.le (le_min_iff.mp ht).1 hy ha hw
  have sharpE := (sharp δ y a w hd.le (le_min_iff.mp (le_min_iff.mp ht).2).1 hy ha hw).2
  dsimp only at tanE sharpE
  rw [rep] at tanE sharpE
  rw [ax] at sharpE
  have dist : ‖z-y‖ ≤ V*δ^2 := (move δ y ξ hd (le_min_iff.mp (le_min_iff.mp ht).2).2 hy nx nw).1
  let e := z-y+δ^2 • Robust.metricGrad D.metric (Flat.hV D.flat) y+(x^2/2) • Robust.metricGrad D.metric D.flat.s y
  let f := D.flat.s z-D.flat.s y-δ^2*Robust.b (reference D) y+(Robust.slope (reference D) y)^2*x^2/2
  have eb : ‖e‖ ≤ C*δ^3 := by
    change ‖z-y+δ^2 • (_+(a^2/2) • _)‖ ≤ _ at tanE
    rw [smul_add,smul_smul,←add_assoc] at tanE
    have prod : δ^2*(a^2/2)=x^2/2 := by rw [←ax]; ring
    rwa [prod] at tanE
  have fb : |f| ≤ J*δ^3 := by dsimp only [f]; rwa [mul_comm ((Robust.slope (reference D) y)^2)]
  have nF := mul_le_mul fb (bound y hy) (norm_nonneg _) (mul_nonneg jp.le (pow_nonneg hd.le _))
  have nN := mul_le_mul pz ((lip.norm_sub_le hz hy).trans (mul_le_mul_of_nonneg_left dist L.coe_nonneg))
    (norm_nonneg _) (mul_nonneg hA hd.le)
  rw [corrected_identity D y z (δ^2) (x^2) (sub hy).2.2]
  change ‖e-f • transverse D y-(D.flat.s z-2) • (transverse D z-transverse D y)‖ ≤ _
  calc
    _ ≤ ‖e‖+‖f • transverse D y‖+‖(D.flat.s z-2) • (transverse D z-transverse D y)‖ :=
      (norm_sub_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)
    _ ≤ _ := by simp only [norm_smul,Real.norm_eq_abs]; linarith only [eb,nF,nN]

#print axioms corrected_identity
#print axioms field_bounds
#print axioms projected_step
end EoS.R5.Cone.Position

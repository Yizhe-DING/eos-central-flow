module
public import EoS.R5ConeCompact
public import EoS.R5ConeMetricStep
public import EoS.R5RobustSharpStep
public import EoS.R5FlatCovarianceTube

/-! Compact tangent and sharpness laws for the cone step. The reference map
uses the same variable metric. Its local laws transfer by a cubic comparison
inside a compact neighborhood in the spectral domain. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone
open Flat (Vec Pt)
open Set Metric
variable {m q : ℕ}

private theorem scaled_input (D : Flat.Data m q) {B δ a : ℝ} {y : Vec m} {w : Vec (q+1)}
    (hy : y ∈ D.openSet) (hB : 0 ≤ B) (hd : 0 ≤ δ) (h1 : δ ≤ 1) (ha : |a| ≤ B) (hw : ‖w‖ ≤ B) :
    let ξ := δ • (a • D.v y) + δ^2 • w
    ‖ξ‖ ≤ (2*B)*δ ∧ ‖Flat.perp D y ξ‖ ≤ (2*B)*scale D (δ^2) y ξ := by
  let v := D.v y
  let ξ := δ • (a • v) + δ^2 • w
  have hv : ‖v‖ = 1 := D.unit y hy
  have d2 : δ^2 ≤ δ := by nlinarith [mul_nonneg hd (sub_nonneg.mpr h1)]
  have split : Flat.perp D y ξ = δ^2 • (w - inner ℝ v w • v) := by
    have unit : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq,hv]; norm_num
    change ξ - inner ℝ v ξ • v = _
    simp only [ξ,inner_add_right,real_inner_smul_right,unit,mul_one,smul_smul,add_smul,smul_sub]
    abel
  have orthnorm : ‖w-inner ℝ v w • v‖ ≤ 2*B := by
    have bound := abs_real_inner_le_norm v w
    rw [hv,one_mul] at bound
    exact (norm_sub_le ..).trans (by rw [norm_smul,Real.norm_eq_abs,hv,mul_one]; linarith)
  refine ⟨(norm_add_le ..).trans ?_,?_⟩
  · simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd,abs_of_nonneg (sq_nonneg δ),D.unit y hy,mul_one]
    nlinarith only [mul_le_mul_of_nonneg_left ha hd,mul_le_mul d2 hw (norm_nonneg _) hd]
  · change ‖Flat.perp D y ξ‖ ≤ _
    rw [split,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg δ)]
    exact (mul_le_mul_of_nonneg_left orthnorm (sq_nonneg δ)).trans
      (by dsimp only [scale]; nlinarith only [mul_nonneg hB (sq_nonneg (inner ℝ (D.v y) ξ))])

theorem tangent_step {mode : FiberBound} (D : Data m q) (adm : AdmissibleFor mode D.flat D.remainder)
    {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ D.flat.openSet) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C μ : ℝ, 1 ≤ C ∧ 0 < μ ∧ ∀ δ y a w, 0 ≤ δ → δ ≤ μ → y ∈ K → |a| ≤ B → ‖w‖ ≤ B →
      let ξ := δ • (a • D.flat.v y) + δ^2 • w
      ‖((step D (δ^2) (y,ξ)).1-y) + δ^2 •
        (Robust.metricGrad D.metric (Flat.hV D.flat) y + (a^2/2) • Robust.metricGrad D.metric D.flat.s y)‖
          ≤ C*δ^3 := by
  have pB : 0≤2*B := by positivity
  obtain ⟨A,r,hA,hr,H⟩ := Robust.tangent_step (reference D) hk sub hB
  obtain ⟨J,s,hJ,hs,G⟩ := compact_scaled_bounds D adm hk sub pB pB
  refine ⟨A+J,min 1 (min r s),by linarith,lt_min one_pos (lt_min hr hs),?_⟩
  intro δ y a w hd ht hy ha hw
  obtain ⟨h1,hr',hs'⟩ := le_min_iff.mp ht |>.imp_right le_min_iff.mp
  obtain ⟨nx,wx⟩ := scaled_input D.flat (sub hy) hB hd h1 ha hw
  have e := (G δ y _ hd hs' hy nx wx).1
  have ref := H δ y a w hd hr' hy ha hw
  dsimp only [step,Prod.fst_add]
  rw [show ∀ z e y F : Vec m, (z+e-y)+F=(z-y+F)+e by intros; abel]
  exact (norm_add_le ..).trans ((add_le_add ref e).trans_eq (by ring))

/-- Both maps stay in the spectral domain. The sharpness is compared at the
actual output and the reference output using the same compact Lipschitz bound. -/
theorem sharp_increment {mode : FiberBound} (D : Data m q) (adm : AdmissibleFor mode D.flat D.remainder)
    {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ D.flat.openSet) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C μ : ℝ, 1 ≤ C ∧ 0 < μ ∧ ∀ δ y a w, 0 ≤ δ → δ ≤ μ → y ∈ K → |a| ≤ B → ‖w‖ ≤ B →
      let ξ := δ • (a • D.flat.v y) + δ^2 • w
      let z := (step D (δ^2) (y,ξ)).1
      z ∈ D.flat.openSet ∧ |D.flat.s z-D.flat.s y-δ^2*Robust.b (reference D) y+
        (δ*a)^2*(Robust.slope (reference D) y)^2/2| ≤ C*δ^3 := by
  have pB : 0≤2*B := by positivity
  obtain ⟨R,hR,dom⟩ := hk.exists_cthickening_subset_open D.flat.isOpen sub
  obtain ⟨L,lip,_⟩ := Flat.Covariance.coefficient_bounds D.flat (hk.cthickening (r:=R)) dom
  obtain ⟨A,r,hA,hr,H⟩ := Robust.sharp_increment (reference D) hk sub hB
  obtain ⟨J,s,hJ,hs,G⟩ := compact_scaled_bounds D adm hk sub pB pB
  obtain ⟨P,t,hP,ht,raw⟩ := Stable.cartesian_base D.flat hk sub pB (2*B)
  obtain ⟨Q,u,hQ,hu,metric⟩ := Stable.metric_difference D hk sub pB (2*B)
  let N := P+Q+J
  have hN : 0<N := by dsimp [N]; positivity
  refine ⟨A+L*J,min (min 1 (R/N)) (min (min r s) (min t u)),
    by linarith [mul_nonneg L.coe_nonneg hJ.le],by positivity,?_⟩
  intro δ y a w hd hsmall hy ha hw
  obtain ⟨hδ,hμ⟩ := le_min_iff.mp hsmall
  obtain ⟨h1,hR'⟩ := le_min_iff.mp hδ
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hμ
  let ξ := δ • (a • D.flat.v y) + δ^2 • w
  let z := (step D (δ^2) (y,ξ)).1
  let v := (Robust.step (reference D) (δ^2) (y,ξ)).1
  let y₁ := (Flat.gd D.flat (δ^2) (y,ξ)).1
  obtain ⟨nx,wx⟩ := scaled_input D.flat (sub hy) hB hd h1 ha hw
  have e : ‖z-v‖ ≤ J*δ^3 := by simpa [z,v,step] using (G δ y ξ hd (le_min_iff.mp h₁).2 hy nx wx).1
  have p : ‖y₁-y‖ ≤ P*δ^2 := raw δ y ξ hd (le_min_iff.mp h₂).1 hy nx wx
  have qv : ‖v-y₁‖ ≤ Q*δ^2 := (metric δ y ξ hd (le_min_iff.mp h₂).2 hy nx wx).1
  have tv : ‖v-y‖ ≤ Q*δ^2+P*δ^2 := (norm_sub_le_norm_sub_add_norm_sub v y₁ y).trans (add_le_add qv p)
  have tz := (norm_sub_le_norm_sub_add_norm_sub z v y).trans (add_le_add e tv)
  have nd := (le_div_iff₀ hN).mp hR'
  have d2 : δ^2≤δ := by nlinarith [mul_nonneg hd (sub_nonneg.mpr h1)]
  have d3 : δ^3≤δ := by nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr h1)]
  have radius : J*δ^3+(Q*δ^2+P*δ^2) ≤ R := by
    dsimp [N] at nd
    nlinarith only [nd,mul_le_mul_of_nonneg_left d2 hQ.le,mul_le_mul_of_nonneg_left d2 hP.le,
      mul_le_mul_of_nonneg_left d3 hJ.le]
  have inz := mem_cthickening_of_dist_le z y R K hy (by rw [dist_eq_norm]; exact tz.trans radius)
  have inv := mem_cthickening_of_dist_le v y R K hy (by
    rw [dist_eq_norm]
    exact tv.trans ((le_add_of_nonneg_left (mul_nonneg hJ.le (pow_nonneg hd 3))).trans radius))
  have ds := lip.norm_sub_le inz inv
  rw [Real.norm_eq_abs] at ds
  have ref := (H δ y a w hd (le_min_iff.mp h₁).1 hy ha hw).2
  refine ⟨dom inz,?_⟩
  let c := δ^2*Robust.b (reference D) y
  let f := (δ*a)^2*(Robust.slope (reference D) y)^2/2
  change |D.flat.s z-D.flat.s y-c+f| ≤ _
  rw [show D.flat.s z-D.flat.s y-c+f=(D.flat.s z-D.flat.s v)+(D.flat.s v-D.flat.s y-c+f) by ring]
  exact (abs_add_le ..).trans ((add_le_add (ds.trans (mul_le_mul_of_nonneg_left e L.coe_nonneg)) ref).trans_eq (by ring))

#print axioms tangent_step
#print axioms sharp_increment
end EoS.R5.Cone

module
public import EoS.R5ConeCriticalTransport

/- Target: keep the coefficients of the signed scalar update coherent as
the true footpoint moves. Progress: sign-corrected compact Lipschitz
controls. Next: use them in the corrected phase pair. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Critical
open Flat (Vec Pt)
open Set
open scoped ContDiff
variable {m q : ℕ}

private theorem aligned_unit_distance (D : Flat.Data m q) {y z : Vec m}
    (hy : y ∈ D.openSet) (hz : z ∈ D.openSet) :
    ‖orientation D y z • D.v z - D.v y‖ ≤ 2*‖Flat.Spectrum.topProjector D z-Flat.Spectrum.topProjector D y‖ := by
  let e := D.v y
  let v := D.v z
  let c := inner ℝ v e
  let P := Flat.Spectrum.topProjector D z-Flat.Spectrum.topProjector D y
  have he : ‖e‖ = 1 := D.unit y hy
  have hv : ‖v‖ = 1 := D.unit z hz
  have coeff : inner ℝ e v = c := real_inner_comm _ _
  have pd : ‖e-c • v‖ ≤ ‖P‖ := by
    have pe : P e = -(e-c • v) := by change c • v-inner ℝ e e • e= _; simp [he]
    simpa only [pe,norm_neg,he,mul_one] using P.le_opNorm e
  have d2 : ‖e-c • v‖^2 = 1-c^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,coeff,he,norm_smul,Real.norm_eq_abs,hv,mul_one,sq_abs]
    ring
  have cs : |c| ≤ 1 := by simpa [c,hv,he] using abs_real_inner_le_norm v e
  have angle : 1-|c| ≤ ‖P‖^2 := by
    have sq := pow_le_pow_left₀ (norm_nonneg _) pd 2
    rw [d2] at sq
    nlinarith only [sq,mul_nonneg (abs_nonneg c) (sub_nonneg.mpr cs),sq_abs c]
  let η := orientation D y z
  have sign : |η|=1 ∧ η*c=|c| := by
    dsimp only [η,orientation]
    change |(if 0≤c then (1:ℝ) else -1)|=1 ∧ (if 0≤c then (1:ℝ) else -1)*c=|c|
    split_ifs with hc
    · simp [abs_of_nonneg hc]
    · simp [abs_of_neg (lt_of_not_ge hc)]
  have dist : ‖η • v-e‖^2 = 2*(1-|c|) := by
    rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,sign.1,he,hv,
      show inner ℝ v e=c from rfl,sign.2]; ring
  change ‖η • v-e‖ ≤ 2*‖P‖
  nlinarith only [dist,angle,norm_nonneg (η • v-e),norm_nonneg P,sq_nonneg ‖P‖]

private theorem oriented_field (D : Flat.Data m q) {S : Set (Vec m)} (hs : IsCompact S)
    (sub : S ⊆ D.openSet) {f : Vec m → N q} (hf : ContDiffOn ℝ ∞ f D.openSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ S, ∀ z ∈ S,
    |orientation D y z*inner ℝ (D.v z) (f z)-inner ℝ (D.v y) (f y)| ≤ C*‖z-y‖ := by
  obtain ⟨L,_,_,_,proj⟩ := Flat.Covariance.coefficient_bounds D hs sub
  obtain ⟨J,lip⟩ : ∃ J, LipschitzOnWith J f S := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
    intro x hx
    obtain ⟨J,V,hV,lip⟩ := (((hf x (sub hx)).contDiffAt (D.isOpen.mem_nhds (sub hx))).of_le
      (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨J,V,mem_nhdsWithin_of_mem_nhds hV,lip⟩
  obtain ⟨M,fn⟩ := hs.bddAbove_image ((hf.continuousOn.mono sub).norm)
  let N := max 1 M
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨1+2*L*N+J,by positivity,?_⟩
  intro y hy z hz
  let v := D.v z
  let e := D.v y
  let η := orientation D y z
  have fz : ‖f z‖ ≤ N := (fn (mem_image_of_mem _ hz)).trans (le_max_right ..)
  have dv := (aligned_unit_distance D (sub hy) (sub hz)).trans
    (mul_le_mul_of_nonneg_left (proj.norm_sub_le hz hy) (by norm_num))
  have de : |inner ℝ (η • v-e) (f z)| ≤ (2*((L:ℝ)*‖z-y‖))*N :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul dv fz (norm_nonneg _) (by positivity))
  have df : |inner ℝ e (f z-f y)| ≤ (J:ℝ)*‖z-y‖ := (abs_real_inner_le_norm ..).trans
    (by simpa [e,D.unit y (sub hy)] using lip.norm_sub_le hz hy)
  change |η*inner ℝ v (f z)-inner ℝ e (f y)| ≤ _
  rw [show η*inner ℝ v (f z)-inner ℝ e (f y) =
    inner ℝ (η • v-e) (f z)+inner ℝ e (f z-f y) by
      rw [inner_sub_left,real_inner_smul_left,inner_sub_right]; ring]
  exact (abs_add_le ..).trans (by nlinarith only [de,df,norm_nonneg (z-y)])

/-- The two sign-dependent coefficient differences use exactly the same
orientation as the transported critical coordinate. -/
theorem signed_fields (D : Flat.Data m q) {S : Set (Vec m)} (hs : IsCompact S)
    (sub : S ⊆ D.openSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ S, ∀ z ∈ S,
      |orientation D y z*Flat.phi D z-Flat.phi D y| +
      |orientation D y z*tilt D z-tilt D y| ≤ C*‖z-y‖ := by
  obtain ⟨A,hA,cubic⟩ := oriented_field D hs sub (Slaving.cubicVector_smooth D)
  obtain ⟨B,hB,tilted⟩ := oriented_field D hs sub (Slaving.drive_gradient_smooth D).contDiffOn
  have cubicId (y : Vec m) : Flat.phi D y = inner ℝ (D.v y) (Flat.cubicVector D y)/6 := by
    rw [Flat.phi,real_inner_comm]
  have tiltId (y : Vec m) : tilt D y = inner ℝ (D.v y) (Flat.VectorCenter.normalGrad D.h (y,0)) := by
    rw [real_inner_comm,Flat.VectorCenter.normalGrad,Flat.grad_pairing]
    rfl
  refine ⟨A/6+B,by positivity,?_⟩
  intro y hy z hz
  have c := cubic y hy z hz
  have d := tilted y hy z hz
  rw [cubicId,cubicId,tiltId,tiltId,show
    orientation D y z * (inner ℝ (D.v z) (Flat.cubicVector D z)/6) - inner ℝ (D.v y) (Flat.cubicVector D y)/6 =
    (orientation D y z * inner ℝ (D.v z) (Flat.cubicVector D z) - inner ℝ (D.v y) (Flat.cubicVector D y))/6 by ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<6)]
  linarith only [c,d]

#print axioms signed_fields
end EoS.R5.Cone.Critical

module
public import EoS.R5ConeDriftFields
public import EoS.R5ConeObservablePair

/-! Read the physical two-step tangent displacement through the varying
slope and confinement functions, uniformly over a regular compact tube. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric.Fields
open Cone
open Flat (Vec)
open Set Filter
open scoped ContDiff Topology
variable {m q : ℕ}

theorem regular_open (D : Cone.Data m q) : IsOpen (Confinement.regular D) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨cb,ca⟩ := Confinement.continuous_fields D hy.1
  exact Filter.Eventually.and (D.flat.isOpen.mem_nhds hy.1)
    ((cb.tendsto.eventually_const_lt hy.2.1).and (ca.tendsto.eventually_const_lt hy.2.2))

/-- The measured squared amplitude Q determines the two-step normal speed.
All derivatives here are evaluated at the actual initial footpoint. -/
theorem scale_pair (D : Cone.Data m q) {K : Set (Vec m)} (hk : IsCompact K)
    (sub : K ⊆ Confinement.regular D) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ t y z Q, 0<t → t≤μ → y∈K → |Q|≤M →
      let g := Robust.metricGrad D.metric (Flat.hV D.flat) y
      let s := Robust.metricGrad D.metric D.flat.s y
      ‖z-y+((2*t^2) • g+(t^2*Q) • s)‖ ≤ M*t^3 →
      let f := b D y-Q/2
      |a D z-a D y-2*t^2*(adot D y+a D y*lam D y*f)| ≤ C*t^3 ∧
      |b D z-b D y-2*t^2*(bdot D y+a D y*beta D y*f)| ≤ C*t^3 := by
  let U := Confinement.regular D
  have sa : ContDiffOn ℝ ∞ (a D) U := fun _ hy => (scales_smooth D hy).1.contDiffWithinAt
  have sb : ContDiffOn ℝ ∞ (b D) U := fun _ hy => (scales_smooth D hy).2.1.contDiffWithinAt
  let g := Robust.metricGrad D.metric (Flat.hV D.flat)
  let s := Robust.metricGrad D.metric D.flat.s
  have gh : ContDiff ℝ ∞ (Flat.hV D.flat) := D.flat.smoothH.comp (contDiff_id.prodMk contDiff_const)
  have cg : ContinuousOn g K := fun _ hy =>
    (ConeMetric.smooth_grad D.metric D.flat.isOpen (sub hy).1 gh.contDiffAt).continuousAt.continuousWithinAt
  have cs : ContinuousOn s K := fun y hy => (ConeMetric.smooth_grad D.metric D.flat.isOpen (sub hy).1
    ((D.flat.smoothS y (sub hy).1).contDiffAt (D.flat.isOpen.mem_nhds (sub hy).1))).continuousAt.continuousWithinAt
  obtain ⟨G,gb⟩ := hk.exists_bound_of_continuousOn cg
  obtain ⟨S,ss⟩ := hk.exists_bound_of_continuousOn cs
  let H := max M (2*G+M*S)
  have mh : M≤H := le_max_left ..
  have hH := hM.trans mh
  obtain ⟨J,c,hJ,hc,la⟩ := observable_pair (a D) (regular_open D) sa hk sub hH
  obtain ⟨L,d,hL,hd,lb⟩ := observable_pair (b D) (regular_open D) sb hk sub hH
  refine ⟨max J L,min c d,hJ.trans_le (le_max_left ..),lt_min hc hd,?_⟩
  intro t y z Q ht hsmall hy hQ g' s' move f
  let v := -((2:ℝ) • g y + Q • s y)
  have vb : ‖v‖ ≤ H := by
    rw [show ‖v‖ = ‖(2:ℝ) • g y + Q • s y‖ from norm_neg _]
    apply (norm_add_le ..).trans
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (gb y hy) (by norm_num))
      (mul_le_mul hQ (ss y hy) (norm_nonneg _) hM)).trans (le_max_right ..)
  have rem : ‖z-y-t^2 • v‖ ≤ H*t^3 := by
    simpa only [v,smul_neg,sub_neg_eq_add,smul_add,smul_smul,mul_comm (t^2) 2] using
      move.trans (mul_le_mul_of_nonneg_right mh (pow_nonneg ht.le 3))
  have va := (la t y z v ht (hsmall.trans (min_le_left ..)) hy vb rem).2
  have vb' := (lb t y z v ht (hsmall.trans (min_le_right ..)) hy vb rem).2
  have normdir : a D y • n D y = s y := by simp [n,smul_smul,(sub hy).2.2.ne',s]
  have vf : v = (2:ℝ) • (F D y + (a D y*f) • n D y) := by
    rw [mul_comm (a D y) f,←smul_smul,normdir]
    change -((2:ℝ) • g y+Q • s y) = (2:ℝ) • (-g y-b D y • s y+(b D y-Q/2) • s y)
    module
  have vel (h : Vec m → ℝ) : t^2*fderiv ℝ h y v =
      2*t^2*(fderiv ℝ h y (F D y)+a D y*fderiv ℝ h y (n D y)*f) := by
    rw [vf,map_smul,map_add,map_smul]; simp only [smul_eq_mul]; ring
  rw [vel] at va vb'
  exact ⟨va.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg ht.le _)),
    vb'.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg ht.le _))⟩

#print axioms scale_pair
end EoS.R5.ConeMetric.Fields

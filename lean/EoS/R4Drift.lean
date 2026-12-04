module

public import EoS.R4Local
public import EoS.R4Transport
public import EoS.R4Reference
public import EoS.R4Tube
public import EoS.R4ActionPairLaw

@[expose] public section
noncomputable section
namespace EoS.R4
open Set

theorem unpack_pack (p : Point) {t : ℝ} (ht : t≠0) : unpack t (pack t p)=p := by
  obtain ⟨x,r,z⟩ := p; simp [unpack,pack]; constructor <;> field_simp
theorem pack_unpack (p : Phase) {t : ℝ} (ht : t≠0) : pack t (unpack t p)=p := by
  obtain ⟨z,x,u⟩ := p; simp [unpack,pack,ht]

theorem compact_jet : CompactJet := by
  intro D T Y hT sol M hM
  obtain ⟨ρ,hρ,K,hK,sub,tube⟩ := compact_tube D T Y hT sol M hM
  obtain ⟨U,correct⟩ := compact_slow_step pair_action_jet D
  obtain ⟨A,hA,bound⟩ := correct K hK sub
  obtain ⟨B,hB,ode⟩ := reference_estimate (M:=M) hT sol
  let L := max A B
  have aL : A ≤ L := le_max_left _ _
  have bL : B ≤ L := le_max_right _ _
  have hL : 1 ≤ L := hA.trans aL
  let out (δ : ℝ) (p : Point) := corrected D U δ (pack δ p)
  refine ⟨L,min ρ 1,hL,lt_min hρ zero_lt_one,out,?_⟩
  intro δ E t hd hcap hE hem ht hend p hn guard
  let f := pack δ p
  let g := scaledStep D δ f
  let W := refPath D Y E t
  let F : Plane := (p.z,out δ p)
  let q := gd D (δ^2) p
  have hk : f∈K := tube δ E t p hd ⟨hE,hem⟩ ⟨ht,by linarith [sq_nonneg δ]⟩ hn
      (guard.trans (min_le_left _ _))
  have small := hcap.trans (one_div_le_one_div_of_le (by linarith : 0<A) aL)
  have d1 : δ ≤ 1 := hcap.trans ((div_le_iff₀ (by linarith : 0<L)).mpr (by linarith))
  have lsmall := (le_div_iff₀ (by linarith : 0<L)).mp hcap
  have rg : unpack δ g=q := by
    change unpack δ (scaledStep D δ (pack δ p))=gd D (δ^2) p
    rw [←gd_unpack,unpack_pack p hd.ne']
  have pq : pack δ q=g := by rw [←rg,pack_unpack _ hd.ne']
  obtain ⟨og,gap,gap',step⟩ := bound δ f hd small hk
  have fp : measured D δ f=physical D (δ^2) p := by
    rw [←measured_eq D δ hd f (sub hk).1,unpack_pack p hd.ne']
  have gp : measured D δ g=physical D (δ^2) q := by rw [←measured_eq D δ hd g og.1,rg]
  have rz : δ*f.2.2=p.r := mul_div_cancel₀ _ hd.ne'
  have rnext : δ*g.2.2=q.r := congrArg Sliding.Point.r rg
  have znext : g.1=q.z := congrArg Sliding.Point.z rg
  have nz : q.x≠0 := by rw [←rg]; exact mul_ne_zero hd.ne' og.2
  have now : ‖obs D (δ^2) p-F‖+|p.r| ≤ L*δ := by
    change max |p.z-p.z| |physical D (δ^2) p-corrected D U δ f|+|p.r| ≤ _
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),←fp,←rz]
    exact gap.trans (mul_le_mul_of_nonneg_right aL hd.le)
  dsimp only
  refine ⟨nz,now,?_,?_,?_,?_⟩
  · change max |q.z-q.z| |physical D (δ^2) q-out δ q|+|q.r| ≤ _
    dsimp only [out]; rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),pq,←gp,←rnext]
    exact gap'.trans (mul_le_mul_of_nonneg_right aL hd.le)
  · change ‖(q.z,out δ q)-F-δ^2 • rhs D F‖ ≤ _
    dsimp only [out]; rw [pq,←znext]
    exact step.trans (mul_le_mul_of_nonneg_right aL (by positivity))
  · have hh := (ode E ⟨hE,hem⟩ t (δ^2) ht (sq_nonneg _) hend).1
    refine hh.trans ?_
    have := mul_le_mul_of_nonneg_left d1 (pow_nonneg hd.le 3)
    calc B*(δ^2)^2 ≤ B*δ^3 := by apply mul_le_mul_of_nonneg_left _ (by linarith); linarith only [this]
         _ ≤ _ := mul_le_mul_of_nonneg_right bL (by positivity)
  · have tri := norm_sub_le_norm_sub_add_norm_sub F (obs D (δ^2) p) W
    rw [norm_sub_rev F (obs D (δ^2) p)] at tri
    have cap1 := guard.trans (min_le_right _ _)
    have near : ‖F-W‖ ≤ 2 := by
      change |p.r|+‖obs D (δ^2) p-W‖ ≤ 1 at cap1
      linarith only [now,lsmall,tri,cap1,abs_nonneg p.r]
    exact ((ode E ⟨hE,hem⟩ t (δ^2) ht (sq_nonneg _) hend).2 F near).trans
      (mul_le_mul_of_nonneg_right bL (norm_nonneg _))

theorem joint_rate : BoundedRateStatement := joint_rate_of_compactJet compact_jet

theorem action_drift : DriftStatement := drift_of_compactJet compact_jet

end EoS.R4

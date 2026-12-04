module

public import EoS.R4GaussianStatement
public import EoS.R4GaussianKicks

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss
open Set

private theorem unpackTilt (D : Data) (δ v : ℝ) (p : Phase) :
    unpack δ (tilt D δ p v)=kick (gd D (δ^2) (unpack δ p)) (δ*v) := by
  rw [gd_unpack]
  simp [tilt,unpack,kick,mul_add]

/-- Joint tube estimate in physical coordinates. The maximum admissible scaled
innovation is determined by the reference path and seed bound. -/
theorem compact_gaussian_jet : CompactGaussianJet := by
  intro D T Y hT sol M hM
  obtain ⟨ρ,hρ,K,hK,sub,tube⟩ := compact_tube D T Y hT sol M hM
  obtain ⟨U,hu,det⟩ := compact_slow_step_smooth pair_action_jet D
  obtain ⟨B,hB,K',hK',sub',kicks⟩ := kickBounds D hu hK sub
  obtain ⟨A,hA,bnd⟩ := det (K∪K') (hK.union hK') (union_subset sub sub')
  obtain ⟨F,hF,ode⟩ := reference_estimate (M:=M) hT sol
  let L := max A (max B F)
  have al : A≤L := le_max_left _ _
  have bl : B≤L := (le_max_left _ _).trans (le_max_right _ _)
  have fl : F≤L := (le_max_right _ _).trans (le_max_right _ _)
  have hL : 1≤L := hA.trans al
  have lp : 0<L := by linarith
  let J (δ : ℝ) (p : Point) := corrected D U δ (pack δ p)
  refine ⟨L,min ρ 1,1/B,hL,lt_min hρ zero_lt_one,by positivity [show 0<B by linarith],J,?_⟩
  intro δ E t hd cap hE hem ht hend p hn guard
  let f := pack δ p
  let g := scaledStep D δ f
  let q := gd D (δ^2) p
  let W := refPath D Y E t
  let P : Plane := (p.z,J δ p)
  have fk : f∈K := tube δ E t p hd ⟨hE,hem⟩ ⟨ht,by linarith [sq_nonneg δ]⟩ hn
      (guard.trans (min_le_left _ _))
  have small {k : ℝ} (hk : 1≤k) (kl : k≤L) : δ≤1/k :=
    cap.trans (one_div_le_one_div_of_le (by linarith) kl)
  have d1 : δ≤1 := by simpa using small (k:=1) le_rfl hL
  have lsmall : δ*L≤1 := (le_div_iff₀ lp).mp cap
  have rg : unpack δ g=q := by
    change unpack δ (scaledStep D δ (pack δ p))=gd D (δ^2) p
    rw [←gd_unpack,unpack_pack p hd.ne']
  have pq : pack δ q=g := by rw [←rg,pack_unpack _ hd.ne']
  obtain ⟨_,gap,_,step⟩ := bnd δ f hd (small hA al) (Or.inl fk)
  have fp : measured D δ f=physical D (δ^2) p := by
    rw [←measured_eq D δ hd f (sub fk).1,unpack_pack p hd.ne']
  have rz : δ*f.2.2=p.r := mul_div_cancel₀ _ hd.ne'
  have zg : g.1=q.z := congrArg Sliding.Point.z rg
  have now : ‖obs D (δ^2) p-P‖+|p.r|≤L*δ := by
    change max |p.z-p.z| |physical D (δ^2) p-corrected D U δ f|+|p.r|≤_
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),←fp,←rz]
    exact gap.trans (mul_le_mul_of_nonneg_right al hd.le)
  dsimp only
  refine ⟨now,?_,?_,?_,?_⟩
  · change ‖(q.z,J δ q)-P-δ^2 • rhs D P‖≤_
    dsimp only [J]; rw [pq,←zg]
    exact step.trans (mul_le_mul_of_nonneg_right al (by positivity))
  · have trunc := (ode E ⟨hE,hem⟩ t (δ^2) ht (sq_nonneg _) hend).1
    refine trunc.trans ?_
    have d4 := mul_le_mul_of_nonneg_left d1 (pow_nonneg hd.le 3)
    calc F*(δ^2)^2 ≤ F*δ^3 := by apply mul_le_mul_of_nonneg_left _ (by linarith); linarith only [d4]
         _ ≤ _ := mul_le_mul_of_nonneg_right fl (by positivity)
  · have tri := norm_sub_le_norm_sub_add_norm_sub P (obs D (δ^2) p) W
    rw [norm_sub_rev P (obs D (δ^2) p)] at tri
    have cap1 : |p.r|+‖obs D (δ^2) p-W‖≤1 := guard.trans (min_le_right _ _)
    have near : ‖P-W‖≤2 := by linarith only [now,lsmall,tri,cap1,abs_nonneg p.r]
    exact ((ode E ⟨hE,hem⟩ t (δ^2) ht (sq_nonneg _) hend).2 P near).trans
      (mul_le_mul_of_nonneg_right fl (norm_nonneg _))
  · intro v hv
    let h (s : ℝ) := tilt D δ f s
    let b (s : ℝ) := kick q (δ*s)
    have un (s : ℝ) : unpack δ (h s)=b s := by
      change unpack δ (tilt D δ (pack δ p) s)=kick (gd D (δ^2) p) (δ*s)
      rw [unpackTilt,unpack_pack p hd.ne']
    have pk (s : ℝ) : pack δ (b s)=h s := by rw [←un,pack_unpack _ hd.ne']
    have pairs := kicks δ f v hd.le (small hB bl) fk hv
    obtain ⟨safe,one,two⟩ := pairs
    have om := sub' safe
    have physical' : physical D (δ^2) (b v)=measured D δ (h v) := by
      rw [←un,measured_eq D δ hd _ om.1]
    have rr : δ*(h v).2.2=(b v).r := congrArg Sliding.Point.r (un v)
    have nn : (b v).x≠0 := by rw [←un]; exact mul_ne_zero hd.ne' om.2
    have approx := (bnd δ (h v) hd (small hA al) (Or.inr safe)).2.1
    change (b v).x≠0 ∧ ‖obs D (δ^2) (b v)-((b v).z,J δ (b v))‖+|(b v).r|≤L*δ ∧
        |J δ (b v)-J δ q|≤L*|v| ∧ |(J δ (b v)-J δ q)+(J δ (b (-v))-J δ q)|≤L*v^2
    refine ⟨nn,?_,?_,?_⟩
    · change max |(b v).z-(b v).z| |physical D (δ^2) (b v)-J δ (b v)|+|(b v).r|≤_
      dsimp only [J]
      rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),physical',pk,←rr]
      exact approx.trans (mul_le_mul_of_nonneg_right al hd.le)
    · dsimp only [J]; rw [pk,pq]
      exact one.trans (mul_le_mul_of_nonneg_right bl (abs_nonneg _))
    · dsimp only [J]; rw [pk,pk,pq]
      exact two.trans (mul_le_mul_of_nonneg_right bl (sq_nonneg _))

example : type_of% compact_gaussian_jet = CompactGaussianJet := rfl
#print axioms compact_gaussian_jet

end EoS.R4.Gauss

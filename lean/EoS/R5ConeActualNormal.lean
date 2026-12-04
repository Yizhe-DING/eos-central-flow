module
public import EoS.R5ConeNormalTaylor
public import EoS.R5ConeCompact
public import EoS.R5FlatCovarianceTube
public import EoS.R5ConeMetricStep
public import EoS.R5ConeSlavedGraph

/- Target: extract the forced stable recurrence from the actual cone map.
   Progress: quadratic normal expansion and moving projector estimates.
   Next: transport the explicit graph over a controlled prefix. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Slaving
open Flat (Vec Pt)
open Set
variable {m q : ℕ}

private def P (D : Flat.Data m q) (y : Vec m) :=
  ContinuousLinearMap.id ℝ _ - Flat.Spectrum.topProjector D y

private theorem perp_norm (D : Flat.Data m q) (y : Vec m) (hy : y ∈ D.openSet) (u : Vec (q+1)) :
    ‖P D y u‖ ≤ 2*‖u‖ := by
  change ‖u-inner ℝ (D.v y) u • D.v y‖ ≤ _
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,D.unit y hy,mul_one]
  have est := abs_real_inner_le_norm (D.v y) u
  rw [D.unit y hy,one_mul] at est
  linarith

theorem actual_expansion {mode : FiberBound} (D : Cone.Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ y ξ, 0 < δ → δ ≤ μ → y ∈ S →
      ‖ξ‖ ≤ A*δ → ‖Flat.perp D.flat y ξ‖ ≤ A*δ^2 →
      let z := step D (δ^2) (y,ξ)
      let H := Flat.Spectrum.hessian D.flat y
      let x := inner ℝ (D.flat.v y) ξ
      let f := (x^2/2) • Flat.cubicVector D.flat y + δ^2 • Flat.VectorCenter.normalGrad D.flat.h (y,0)
      ‖z.1-y‖ ≤ C*δ^2 ∧ ‖z.2-(ξ-H ξ-f)‖ ≤ C*δ^3 := by
  obtain ⟨L,hL,taylor⟩ := Cone.NormalTaylor.normal_step D.flat hs sub A
  obtain ⟨J,c,hJ,hc,rem⟩ := compact_scaled_bounds D adm hs sub hA hA
  obtain ⟨N,b,hN,hb,mdiff⟩ := Stable.metric_difference D hs sub hA A
  obtain ⟨M,r,hM,hr,base⟩ := Stable.cartesian_base D.flat hs sub hA A
  let C := L+J+N+M
  have posL : 0 < L := by linarith
  refine ⟨C,min 1 (min (1/L) (min c (min b r))),by dsimp [C]; positivity,by positivity,?_⟩
  intro δ y ξ hp hsmall hy hx hw
  obtain ⟨d1,dL,dc,db,dr⟩ := le_min_iff.mp hsmall |>.imp_right le_min_iff.mp |>.imp_right
    (And.imp_right le_min_iff.mp) |>.imp_right (And.imp_right (And.imp_right le_min_iff.mp))
  let x := inner ℝ (D.flat.v y) ξ
  let a := x/δ
  let w := (δ^2)⁻¹ • Flat.perp D.flat y ξ
  have ha : |a| ≤ A := by
    rw [show |a|=|x|/δ by simp [a,abs_div,abs_of_pos hp],div_le_iff₀ hp]
    exact (abs_real_inner_le_norm _ _).trans (by simpa [D.flat.unit y (sub hy)] using hx)
  have ws : ‖w‖ ≤ A := by
    rw [show ‖w‖=‖Flat.perp D.flat y ξ‖/δ^2 by simp [w,norm_smul,div_eq_inv_mul]]
    exact (div_le_iff₀ (sq_pos_of_pos hp)).mpr hw
  have ax : δ*a=x := by dsimp [a]; field_simp
  have split : δ • (a • D.flat.v y)+δ^2 • w=ξ := by
    rw [smul_smul,ax,show δ^2 • w = Flat.perp D.flat y ξ by simp [w,smul_smul,hp.ne']]
    dsimp [Flat.perp,x]; abel
  have cone := hw.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg x)) hA)
  let raw := Flat.gd D.flat (δ^2) (y,ξ)
  let ref := Robust.step (reference D) (δ^2) (y,ξ)
  let e := D.remainder (δ^2) (y,ξ)
  let H := Flat.Spectrum.hessian D.flat y
  let f := (x^2/2) • Flat.cubicVector D.flat y + δ^2 • Flat.VectorCenter.normalGrad D.flat.h (y,0)
  obtain ⟨ey,ex⟩ := rem δ y ξ hp.le dc hy hx cone
  obtain ⟨md,refx⟩ := mdiff δ y ξ hp.le db hy hx cone
  have rawy := base δ y ξ hp.le dr hy hx cone
  change ‖ref.1-raw.1‖ ≤ _ at md
  change ref.2=raw.2 at refx
  have rt := taylor δ y a w hp.le dL hy ha ws
  dsimp only at rt
  rw [split,smul_add,smul_smul,
    show δ^2*(a^2/2)=x^2/2 by rw [← ax]; ring] at rt
  change ‖(ref.1+e.1)-y‖ ≤ C*δ^2 ∧ ‖(ref.2+e.2)-(ξ-H ξ-f)‖ ≤ C*δ^3
  constructor
  · rw [show (ref.1+e.1)-y=((ref.1-raw.1)+(raw.1-y))+e.1 by abel]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) le_rfl).trans
    apply (add_le_add (add_le_add md rawy) ey).trans
    dsimp [C]
    nlinarith only [mul_nonneg (mul_nonneg hJ.le (sq_nonneg δ)) (sub_nonneg.mpr d1),
      mul_nonneg posL.le (sq_nonneg δ)]
  · rw [refx,show (raw.2+e.2)-(ξ-H ξ-f)=e.2-((ξ-raw.2)-H ξ-f) by abel]
    apply (norm_sub_le _ _).trans
    apply (add_le_add ex rt).trans
    dsimp [C]
    nlinarith only [mul_nonneg (add_nonneg hN.le hM.le) (pow_nonneg hp.le 3)]

private theorem linear_perp (D : Flat.Data m q) (y : Vec m) (hy : y ∈ D.openSet)
    (ξ : Vec (q+1)) : linear D y (Flat.perp D y ξ) = linear D y ξ := by
  let v := D.v y
  have eig : Flat.Spectrum.hessian D y v = D.s y • v :=
    (Flat.Spectrum.hessian_eq D y v).trans (D.eig y hy)
  have kill : P D y v = 0 := by
    change v - inner ℝ v v • v = 0
    simp [v,D.unit y hy]
  have lv : linear D y v = 0 := by
    change P D y (v-Flat.Spectrum.hessian D y v)=0
    rw [eig,map_sub,map_smul,kill,smul_zero,sub_zero]
  change linear D y (ξ-inner ℝ v ξ • v) = _
  rw [map_sub,map_smul,lv,smul_zero,sub_zero]

/-- At the next footpoint the forced affine update has only a cubic
remainder. Both endpoints may use independently chosen eigenvector signs. -/
theorem affine_stable_step {mode : FiberBound} (D : Cone.Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ y ξ, 0 < δ → δ ≤ μ → y ∈ S →
      ‖ξ‖ ≤ A*δ → ‖Flat.perp D.flat y ξ‖ ≤ A*δ^2 →
      let z := step D (δ^2) (y,ξ)
      let x := inner ℝ (D.flat.v y) ξ
      z.1 ∈ S → ‖z.2‖ ≤ A*δ →
      ‖Flat.perp D.flat z.1 z.2 - (linear D.flat y (Flat.perp D.flat y ξ) -
        force D.flat (δ^2) x y)‖ ≤ C*δ^3 := by
  obtain ⟨L,μ,hL,hμ,expansion⟩ := actual_expansion D adm hs sub hA
  obtain ⟨J,_,_,_,lip⟩ := Flat.Covariance.coefficient_bounds D.flat hs sub
  refine ⟨2*L+(J:ℝ)*L*A,μ,by positivity,hμ,?_⟩
  intro δ y ξ hp hsmall hy hx hw
  dsimp only
  intro hz hn
  let z := step D (δ^2) (y,ξ)
  let x := inner ℝ (D.flat.v y) ξ
  let H := Flat.Spectrum.hessian D.flat y
  let f := (x^2/2) • Flat.cubicVector D.flat y + δ^2 • Flat.VectorCenter.normalGrad D.flat.h (y,0)
  obtain ⟨dy,norm⟩ := expansion δ y ξ hp hsmall hy hx hw
  change ‖z.1-y‖ ≤ _ at dy
  change ‖z.2-(ξ-H ξ-f)‖ ≤ _ at norm
  have pf : P D.flat y f = force D.flat (δ^2) x y := by
    unfold f force coupling drive
    rw [map_add,map_smul,map_smul,smul_smul]
    change (x^2/2) • _ + _ = (x^2*(1/2)) • _ + _
    rw [div_eq_mul_inv,one_div]
    rfl
  have core : ‖P D.flat y z.2-(linear D.flat y (Flat.perp D.flat y ξ)-force D.flat (δ^2) x y)‖
      ≤ 2*(L*δ^3) := by
    rw [linear_perp _ _ (sub hy),← pf]
    change ‖P D.flat y z.2-(P D.flat y (ξ-H ξ)-P D.flat y f)‖ ≤ _
    rw [← map_sub,← map_sub]
    exact (perp_norm D.flat y (sub hy) _).trans (mul_le_mul_of_nonneg_left norm (by norm_num))
  have move : ‖P D.flat z.1 z.2-P D.flat y z.2‖ ≤ ((J:ℝ)*(L*δ^2))*(A*δ) := by
    let T := Flat.Spectrum.topProjector D.flat
    rw [show P D.flat z.1 z.2-P D.flat y z.2 = -((T z.1-T y) z.2) by
      change (z.2-T z.1 z.2)-(z.2-T y z.2) = _
      rw [sub_apply]; abel,norm_neg]
    exact ((T z.1-T y).le_opNorm _).trans (mul_le_mul ((lip.norm_sub_le hz hy).trans
      (mul_le_mul_of_nonneg_left dy J.coe_nonneg)) hn (norm_nonneg _) (by positivity))
  let d := linear D.flat y (Flat.perp D.flat y ξ)-force D.flat (δ^2) x y
  change ‖P D.flat z.1 z.2 - d‖ ≤ _
  rw [show P D.flat z.1 z.2-d=(P D.flat z.1 z.2-P D.flat y z.2)+(P D.flat y z.2-d) by abel]
  exact (norm_add_le _ _).trans ((add_le_add move core).trans (by ring_nf; exact le_rfl))

#print axioms actual_expansion
#print axioms affine_stable_step
end EoS.R5.Cone.Slaving

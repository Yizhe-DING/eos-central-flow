module
public import EoS.R5ConeReferenceCubic

/- Goal: cancel the smooth cubic tangent defect of the reference gradient
under a physical near-reflection. Progress: control rescaled stable and
critical coordinates in ordinary vector norms. Next: use actual_pair. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone
open Flat (Vec Pt)
open Set Metric
open scoped ContDiff
variable {m q : ℕ}

def referenceTangentError (D : Cone.Data m q) (ε : ℝ) (p : Pt m q) :=
  ((Robust.step (reference D) ε p).1-p.1) +
    (ε • Robust.metricGrad D.metric (Flat.hV D.flat) p.1 +
      ((inner ℝ (D.flat.v p.1) p.2)^2/2) • Robust.metricGrad D.metric D.flat.s p.1)

private def parameters (D : Flat.Data m q) (t : ℝ) (p : Pt m q) : TangentParameters m q :=
  (p.1,t⁻¹ • p.2,(t^2)⁻¹ • Flat.perp D p.1 p.2)

private theorem tangent_lift (D : Cone.Data m q) {t : ℝ} (ht : t≠0) (p : Pt m q)
    (hy : p.1 ∈ D.flat.openSet) :
    tangentDefect D (t,parameters D.flat t p) = referenceTangentError D (t^2) p := by
  let T := Flat.Spectrum.topProjector D.flat p.1
  let a := inner ℝ (D.flat.v p.1) p.2
  have rep : t • T (t⁻¹ • p.2) + t^2 • ((t^2)⁻¹ • Flat.perp D.flat p.1 p.2) = p.2 := by
    simp [map_smul,smul_smul,ht,T,Flat.Spectrum.topProjector_apply,Flat.perp]
  have mag : t^2*(inner ℝ (T (t⁻¹ • p.2)) (T (t⁻¹ • p.2))/2)=a^2/2 := by
    rw [map_smul,Flat.Spectrum.topProjector_apply,real_inner_self_eq_norm_sq,norm_smul,norm_smul,
      D.flat.unit p.1 hy,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,sq_abs,sq_abs]
    dsimp [a]
    field_simp [ht]
  change _ + t^2 • (_ + _ • _) = _
  dsimp only [tangentDefect,parameters]
  rw [rep,smul_add,smul_smul,mag]
  rfl

private theorem perp_change (D : Flat.Data m q) (y z : Vec m) (ξ ν : Vec (q+1))
    (hy : y ∈ D.openSet) :
    ‖Flat.perp D z ν-Flat.perp D y ξ‖ ≤
      ‖Flat.Spectrum.topProjector D z-Flat.Spectrum.topProjector D y‖*‖ν‖ +
      ‖Flat.perp D y (ν-flip D y ξ)‖ := by
  let T := Flat.Spectrum.topProjector D
  let P := ContinuousLinearMap.id ℝ (Vec (q+1))-T y
  let v := D.v y
  have kill : P v=0 := by change v-inner ℝ v v • v = 0; simp [v,D.unit y hy]
  have fl : P (flip D y ξ) = Flat.perp D y ξ := by
    change P (Flat.perp D y ξ-inner ℝ v ξ • v) = _
    rw [map_sub,map_smul,kill,smul_zero,sub_zero]
    change Flat.perp D y ξ-inner ℝ v (Flat.perp D y ξ) • v = _
    simp [Flat.perp,v,inner_sub_right,real_inner_smul_right,D.unit y hy]
  have eqn : Flat.perp D z ν-Flat.perp D y ξ =
      -((T z-T y) ν) + P (ν-flip D y ξ) := by
    rw [map_sub,fl,sub_apply]
    change (ν-T z ν)-Flat.perp D y ξ = -(T z ν-T y ν)+((ν-T y ν)-Flat.perp D y ξ)
    abel
  rw [eqn]
  refine (norm_add_le ..).trans ?_
  rw [norm_neg]
  exact add_le_add ((T z-T y).le_opNorm _) le_rfl

/-- The order-four defect allows an arbitrary stable entrance. Its
remaining contribution is linear in the incoming stable displacement
from the critical reflection, with gain δ. -/
theorem reference_tangent_pair (D : Cone.Data m q) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0<C ∧ ∀ δ (p n : Pt m q), 0<δ → δ≤1 → p.1∈S → n.1∈S →
      ‖p.2‖≤A*δ → ‖n.2‖≤A*δ → ‖Flat.perp D.flat p.1 p.2‖ ≤ A*δ^2 →
      ‖Flat.perp D.flat n.1 n.2‖ ≤ A*δ^2 → ‖n.1-p.1‖ ≤ A*δ^2 →
      let h := n.2-flip D.flat p.1 p.2
      ‖h‖ ≤ A*δ^2 →
      ‖referenceTangentError D (δ^2) p + referenceTangentError D (δ^2) n‖ ≤
        C*(δ^4+δ*‖Flat.perp D.flat p.1 h‖) := by
  obtain ⟨Q,sQ,factor⟩ := reference_cubic_factor D
  let N := closedBall (0:Vec (q+1)) A
  let K := Icc (-1:ℝ) 1 ×ˢ (S ×ˢ (N ×ˢ N))
  have hk : IsCompact K := isCompact_Icc.prod (hs.prod ((isCompact_closedBall ..).prod (isCompact_closedBall ..)))
  have op := (isOpen_univ (X:=ℝ)).prod (D.flat.isOpen.preimage (continuous_fst (X:=Vec m) (Y:=Vec (q+1) × Vec (q+1))))
  obtain ⟨L,lip⟩ : ∃ L, LipschitzOnWith L Q K := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
    intro x hx
    have mem : x ∈ univ ×ˢ {p : TangentParameters m q | p.1∈D.flat.openSet} := ⟨mem_univ _,sub hx.2.1⟩
    obtain ⟨L,V,hV,v⟩ := ((sQ.contDiffAt (op.mem_nhds mem)).of_le
      (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,v⟩
  obtain ⟨J,_,_,_,proj⟩ := Flat.Covariance.coefficient_bounds D.flat hs sub
  let M := 2+3*A+(J:ℝ)*A^2
  have m1 : 1 ≤ M := by dsimp [M]; nlinarith only [hA,mul_nonneg J.coe_nonneg (sq_nonneg A)]
  refine ⟨1+(L:ℝ)*M,by positivity,?_⟩
  intro δ p n hd h1 hy hz nx nn wx wn move h mismatch
  let α := (δ,parameters D.flat δ p)
  let β := (-δ,parameters D.flat (-δ) n)
  have dn : δ≠0 := hd.ne'
  have d2 : 0<δ^2 := sq_pos_of_pos hd
  have member {s : ℝ} {a : Pt m q} (sa : |s|=δ) (ay : a.1∈S) (ax : ‖a.2‖ ≤ A*δ)
      (aw : ‖Flat.perp D.flat a.1 a.2‖ ≤ A*δ^2) : (s,parameters D.flat s a) ∈ K := by
    refine ⟨abs_le.mp (sa.trans_le h1),ay,?_,?_⟩
    · change s⁻¹ • a.2 ∈ closedBall 0 A
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,sa,← div_eq_inv_mul]
      exact (div_le_iff₀ hd).mpr ax
    · change (s^2)⁻¹ • Flat.perp D.flat a.1 a.2 ∈ closedBall 0 A
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_pow,sa,← div_eq_inv_mul]
      exact (div_le_iff₀ d2).mpr aw
  have mα : α ∈ K := member (abs_of_pos hd) hy nx wx
  have mβ : β ∈ K := member (by simp [abs_of_pos hd]) hz nn wn
  let w := Flat.perp D.flat p.1 p.2
  let e := ‖Flat.perp D.flat p.1 h‖
  have ep : 0 ≤ e := norm_nonneg _
  have gap := perp_change D.flat p.1 n.1 p.2 n.2 (sub hy)
  have rot := mul_le_mul ((proj.norm_sub_le hz hy).trans (mul_le_mul_of_nonneg_left move J.coe_nonneg))
    nn (norm_nonneg _) (by positivity)
  have wdiff : ‖Flat.perp D.flat n.1 n.2-w‖ ≤ (J:ℝ)*A^2*δ^3+e :=
    gap.trans (by dsimp only [e,h]; nlinarith only [rot])
  have xsum : ‖p.2+n.2‖ ≤ 3*A*δ^2 := by
    have eqn : p.2+n.2=w+w+h := by dsimp only [h,w,flip,Flat.perp]; abel
    rw [eqn]
    exact (norm_add_le ..).trans ((add_le_add (norm_add_le ..) mismatch).trans (by linarith only [wx]))
  have xdiff : ‖α.2.2.1-β.2.2.1‖ ≤ 3*A*δ := by
    change ‖δ⁻¹ • p.2-(-δ)⁻¹ • n.2‖ ≤ _
    rw [inv_neg,neg_smul,sub_neg_eq_add,← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),←div_eq_inv_mul]
    exact (div_le_iff₀ hd).mpr (xsum.trans_eq (by ring))
  have sd : ‖α.2.2.2-β.2.2.2‖ ≤ (J:ℝ)*A^2*δ+e/δ^2 := by
    change ‖(δ^2)⁻¹ • w-((-δ)^2)⁻¹ • Flat.perp D.flat n.1 n.2‖ ≤ _
    rw [neg_sq,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr d2),← div_eq_inv_mul,norm_sub_rev]
    apply (div_le_iff₀ d2).mpr
    convert wdiff using 1
    field_simp [dn]
  let B := M*δ+e/δ^2
  have dB : 2*δ ≤ B := by
    dsimp [B,M]
    nlinarith only [div_nonneg ep d2.le,mul_nonneg hA hd.le,
      mul_nonneg (mul_nonneg J.coe_nonneg (sq_nonneg A)) hd.le]
  have xB : 3*A*δ ≤ B := by
    dsimp [B,M]
    nlinarith only [div_nonneg ep d2.le,hd,
      mul_nonneg (mul_nonneg J.coe_nonneg (sq_nonneg A)) hd.le]
  have yB : ‖p.1-n.1‖ ≤ B := by
    rw [norm_sub_rev]
    apply move.trans
    apply le_trans _ xB
    nlinarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg hA hd.le),mul_nonneg hA hd.le]
  have sB : (J:ℝ)*A^2*δ+e/δ^2 ≤ B := by dsimp [B,M]; nlinarith only [hd,mul_nonneg hA hd.le]
  have distance : ‖α-β‖ ≤ B := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff]
    refine ⟨?_,yB,xdiff.trans xB,sd.trans sB⟩
    change ‖δ-(-δ)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ δ- -δ)]
    linarith only [dB]
  have dif := (lip.norm_sub_le mα mβ).trans (mul_le_mul_of_nonneg_left distance L.coe_nonneg)
  have eα := (tangent_lift D dn p (sub hy)).symm.trans (factor δ _ _ _ (sub hy))
  have eβ := (tangent_lift D (neg_ne_zero.mpr dn) n (sub hz)).symm.trans (factor (-δ) _ _ _ (sub hz))
  change referenceTangentError D ((-δ)^2) n = (-δ)^3 • Q β at eβ
  rw [neg_sq] at eβ
  rw [eα,eβ,show (-δ)^3= -(δ^3) by ring,neg_smul,← sub_eq_add_neg,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hd.le 3)]
  apply (mul_le_mul_of_nonneg_left dif (pow_nonneg hd.le 3)).trans
  change δ^3*((L:ℝ)*(M*δ+e/δ^2)) ≤ (1+(L:ℝ)*M)*(δ^4+δ*e)
  have cancel : δ^3*(e/δ^2)=δ*e := by field_simp
  have lm : (L:ℝ) ≤ L*M := by simpa using mul_le_mul_of_nonneg_left m1 L.coe_nonneg
  nlinarith only [cancel,pow_nonneg hd.le 4,mul_nonneg hd.le ep,
    mul_le_mul_of_nonneg_right lm (mul_nonneg hd.le ep),congrArg (fun x => (L:ℝ)*x) cancel]

#print axioms reference_tangent_pair
end EoS.R5.Cone

module
public import EoS.R5ConeFrozenTangentPair

/- Goal: take the physical sharpness differential of the genuine pair
displacement. Progress: retain its full cubic momentum term in the original
chart. Next: use the paired log law and normalize by slope. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone
open Flat (Vec Pt)
open Set Critical
variable {m q : ℕ}

theorem momentum_pair (D : Cone.Data m q) (adm : SplitAdmissible D.flat D.remainder)
    {S : Set (Vec m)} (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A B : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ δ (p : Pt m q) k, 0<δ → δ≤μ →
      ‖Flat.perp D.flat p.1 p.2‖ ≤ B*δ^2 →
      let z (j : ℕ) := (step D (δ^2))^[j] p
      (∀ j ≤ k+1, (z j).1 ∈ S ∧ ‖(z j).2‖ ≤ A*δ ∧ |D.flat.s (z j).1-2| ≤ A*δ) →
      let y := (z k).1
      let g := Robust.b (reference D) y
      let a := Robust.slope (reference D) y
      let Q := (phaseValue D.flat δ (z k))^2
      let u := phaseSharp D.flat δ y
      let next := phaseSharp D.flat δ (z (k+2)).1
      (z (k+2)).1 ∈ D.flat.openSet ∧
        |next-u-2*δ*(g-a^2*Q/2)+δ^2*a^2*u*Q| ≤ C*(δ^3+δ^2*(1-D.flat.gap)^k) := by
  obtain ⟨L,μ,hL,hμ,pair⟩ := frozen_tangent_pair D adm hs sub (B:=B) hA
  obtain ⟨J,hJ,taylor⟩ := Flat.SharpStep.observable_taylor D.flat hs sub L
  obtain ⟨N,hN⟩ := hs.bddAbove_image (((Flat.SharpStep.grad_continuousOn D.flat.isOpen D.flat.smoothS).mono sub).norm)
  let M := max 1 N
  have hM : 0<M := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨J+M*L,min μ (min 1 (1/J)),by positivity,by positivity,?_⟩
  intro δ p k dp dt entry z path y g a Q u next
  obtain ⟨dμ,du⟩ := le_min_iff.mp dt
  obtain ⟨d1,dJ⟩ := le_min_iff.mp du
  have d2 : 0<δ^2 := sq_pos_of_pos dp
  have yy : y ∈ S := (path k (Nat.le_succ k)).1
  let b := (z (k+2)).1-y
  let v := (δ^2)⁻¹ • b
  let gh := Robust.metricGrad D.metric (Flat.hV D.flat) y
  let gs := Robust.metricGrad D.metric D.flat.s y
  let i := δ^2*(1+δ*u)*Q
  let θ := (1-D.flat.gap)^k
  obtain ⟨strong,_,size⟩ := pair δ p k dp dμ entry path
  have vb : ‖v‖ ≤ L := by
    rw [show ‖v‖=‖b‖/δ^2 by simp [v,norm_smul,div_eq_inv_mul]]
    exact (div_le_iff₀ d2).mpr size
  have bv : δ^2 • v=b := by simp [v,smul_smul,d2.ne']
  have endpt : y+δ^2 • v=(z (k+2)).1 := by rw [bv]; dsimp [b]; abel
  have small : δ^2≤δ := by nlinarith only [mul_le_mul_of_nonneg_right d1 dp.le]
  obtain ⟨dom,err⟩ := taylor (δ^2) y v d2.le (small.trans dJ) yy vb
  rw [endpt] at dom err
  have der : δ^2*fderiv ℝ D.flat.s y v=fderiv ℝ D.flat.s y b := by
    calc _ = fderiv ℝ D.flat.s y (δ^2 • v) := ((fderiv ℝ D.flat.s y).map_smul (δ^2) v).symm
         _ = _ := congrArg (fderiv ℝ D.flat.s y) bv
  rw [der] at err
  have sg : fderiv ℝ D.flat.s y gh = -g := by
    rw [ConeMetric.grad_pair D.metric (sub yy)]
    change _ = - -_
    rw [neg_neg]
    rfl
  have ss : fderiv ℝ D.flat.s y gs = a^2 := by
    rw [ConeMetric.grad_pair D.metric (sub yy)]
    symm
    apply Real.sq_sqrt
    by_cases zero : gs=0
    · change 0 ≤ Robust.pairing D.metric y gs gs
      simp [zero,Robust.pairing]
    · exact (D.metric.pos y (sub yy) _ zero).le
  have norm : ‖Flat.grad D.flat.s y‖ ≤ M := (hN (mem_image_of_mem _ yy)).trans (le_max_right ..)
  have eb : |fderiv ℝ D.flat.s y (b+((2*δ^2) • gh+i • gs))| ≤ M*(L*(δ^4+δ^3*θ)) := by
    rw [← Flat.grad_pairing]
    exact (abs_real_inner_le_norm ..).trans (mul_le_mul norm strong (norm_nonneg _) hM.le)
  rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sg,ss] at eb
  let ds := D.flat.s (z (k+2)).1-D.flat.s y
  have sum : |ds-2*δ^2*g+i*a^2| ≤ (J+M*L)*(δ^4+δ^3*θ) := by
    rw [show ds-2*δ^2*g+i*a^2=(ds-fderiv ℝ D.flat.s y b)+(fderiv ℝ D.flat.s y b+((2*δ^2)*(-g)+i*a^2)) by ring]
    apply (abs_add_le ..).trans
    have θ0 : 0 ≤ θ := pow_nonneg (sub_nonneg.mpr D.flat.gap_le_one) _
    nlinarith only [err,eb,mul_nonneg (show 0≤J by linarith) (mul_nonneg (pow_nonneg dp.le 3) θ0)]
  refine ⟨dom,?_⟩
  have diff : next-u=ds/δ := by dsimp [next,u,ds,phaseSharp,y]; ring
  rw [diff,show ds/δ-2*δ*(g-a^2*Q/2)+δ^2*a^2*u*Q=(ds-2*δ^2*g+i*a^2)/δ by
    dsimp [i]; field_simp [dp.ne']; ring,abs_div,abs_of_pos dp,div_le_iff₀ dp]
  exact sum.trans_eq (by dsimp only [θ]; ring)

#print axioms momentum_pair
end EoS.R5.Cone

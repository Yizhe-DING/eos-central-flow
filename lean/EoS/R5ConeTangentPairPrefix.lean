module
public import EoS.R5ConeActualPair
public import EoS.R5ConeReferencePair

/- Goal: pair the two true tangent steps, including the metric gradient,
cone correction and unprepared stable entry. Progress: retain the raw
intensities before freezing the base coefficients. Next: read off sharpness. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone
open Flat (Vec Pt)
open Set
variable {m q : ℕ}

def tangentForce (D : Cone.Data m q) (ε : ℝ) (p : Pt m q) :=
  ε • Robust.metricGrad D.metric (Flat.hV D.flat) p.1 +
  ((inner ℝ (D.flat.v p.1) p.2)^2/2) • Robust.metricGrad D.metric D.flat.s p.1

theorem tangent_pair_prefix (D : Cone.Data m q) (adm : SplitAdmissible D.flat D.remainder)
    {S : Set (Vec m)} (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A B : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ δ (p : Pt m q) k, 0<δ → δ≤μ →
      ‖Flat.perp D.flat p.1 p.2‖ ≤ B*δ^2 →
      let z (j : ℕ) := (step D (δ^2))^[j] p
      (∀ j ≤ k+1, (z j).1 ∈ S ∧ ‖(z j).2‖ ≤ A*δ ∧ |D.flat.s (z j).1-2| ≤ A*δ) →
      ‖((z (k+2)).1-(z k).1)+(tangentForce D (δ^2) (z k)+tangentForce D (δ^2) (z (k+1)))‖ ≤
        C*(δ^4+δ^3*(1-D.flat.gap)^k) := by
  obtain ⟨H,d,_,_,hd,slab⟩ := actual_stable_prefix D adm hs sub (B:=B) hA
  let R := max A H
  have ar : A ≤ R := le_max_left ..
  have hR := hA.trans ar
  obtain ⟨J,c,hJ,hc,move⟩ := Slaving.actual_expansion D adm hs sub hR
  obtain ⟨F,b,hF,hb,mismatch⟩ := Slaving.flip_mismatch_step D adm hs sub hR
  obtain ⟨E,v,hE,hv,layer⟩ := Slaving.actual_entry_layer D adm hs sub (B:=B) hA
  obtain ⟨G,μ,hG,hμ,conePair⟩ := actual_remainder_pair D adm hs sub (B:=B) hA
  let M := max R (max J F)
  have rm : R ≤ M := le_max_left ..
  have jm : J ≤ M := (le_max_left ..).trans (le_max_right ..)
  have fm : F ≤ M := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨L,hL,pair⟩ := reference_tangent_pair D hs sub (hR.trans rm)
  refine ⟨L*(1+F+4*E)+G,min (min d c) (min b (min v (min μ 1))),by positivity,by positivity,?_⟩
  intro δ p k dp dt entry z path
  obtain ⟨l,r⟩ := le_min_iff.mp dt
  obtain ⟨dd,dc⟩ := le_min_iff.mp l
  obtain ⟨db,du⟩ := le_min_iff.mp r
  obtain ⟨dv,dμ1⟩ := le_min_iff.mp du
  obtain ⟨dμ,d1⟩ := le_min_iff.mp dμ1
  let y := (z k).1
  let ξ := (z k).2
  let t := z (k+1)
  have eqn (i : ℕ) : z (i+1) = step D (δ^2) (z i) := Function.iterate_succ_apply' ..
  have path' i (hi : i ≤ k) := path i (hi.trans (Nat.le_succ k))
  obtain ⟨yy,nx,sharp⟩ := path' k le_rfl
  have wr (i : ℕ) (hi : i ≤ k+1) : ‖Flat.perp D.flat (z i).1 (z i).2‖ ≤ R*δ^2 := by
    have wx := slab δ p i dp.le dd entry (fun j hj => ⟨(path j (hj.le.trans hi)).1,(path j (hj.le.trans hi)).2.1⟩)
    exact wx.trans (mul_le_mul_of_nonneg_right (show H ≤ R from le_max_right ..) (sq_nonneg δ))
  have xr := nx.trans (mul_le_mul_of_nonneg_right ar dp.le)
  have bstep := (move δ y ξ dp dc yy xr (wr k (Nat.le_succ k))).1
  obtain ⟨hstep,perp⟩ := mismatch δ y ξ dp db yy xr (wr k (Nat.le_succ k))
    (sharp.trans (mul_le_mul_of_nonneg_right ar dp.le))
  have ee : t = step D (δ^2) (y,ξ) := eqn k
  rw [← ee] at bstep hstep perp
  have est := pair δ (z k) t dp d1 yy (path (k+1) le_rfl).1
    (xr.trans (mul_le_mul_of_nonneg_right rm dp.le))
    ((path (k+1) le_rfl).2.1.trans (mul_le_mul_of_nonneg_right (ar.trans rm) dp.le))
    ((wr k (Nat.le_succ k)).trans (mul_le_mul_of_nonneg_right rm (sq_nonneg δ)))
    ((wr (k+1) le_rfl).trans (mul_le_mul_of_nonneg_right rm (sq_nonneg δ)))
    (bstep.trans (mul_le_mul_of_nonneg_right jm (sq_nonneg δ)))
    (hstep.trans (mul_le_mul_of_nonneg_right fm (sq_nonneg δ)))
  let e := Slaving.error D (δ^2) (z k)
  let m := EntryLayer.memory (fun j => Slaving.linear D.flat (z j).1) (Slaving.error D (δ^2) p) k
  let θ := (1-D.flat.gap)^k
  obtain ⟨hm,he⟩ := layer δ p k dp dv entry path'
  have en : ‖e‖ ≤ θ*(E*δ^2)+E*δ^3 := by
    have tr := norm_add_le m (e-m)
    rw [add_sub_cancel] at tr
    exact tr.trans (add_le_add hm he)
  let u := t.2-flip D.flat y ξ
  have pg : ‖Flat.perp D.flat y u‖ ≤ F*δ^3+4*(θ*(E*δ^2)+E*δ^3) :=
    perp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left en (by norm_num : (0:ℝ) ≤ 4)))
  have mult := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pg dp.le) hL.le
  have θ0 : 0 ≤ θ := pow_nonneg (sub_nonneg.mpr D.flat.gap_le_one) _
  let f (i : ℕ) := tangentForce D (δ^2) (z i)
  let r (i : ℕ) := referenceTangentError D (δ^2) (z i)
  let g (i : ℕ) := (D.remainder (δ^2) (z i)).1
  have rr : ‖r k+r (k+1)‖ ≤ L*(1+F+4*E)*(δ^4+δ^3*θ) := by
    apply est.trans
    nlinarith only [mult,mul_nonneg (mul_nonneg hL.le (add_nonneg zero_le_one hF.le))
      (mul_nonneg (pow_nonneg dp.le 3) θ0)]
  have gg : ‖g k+g (k+1)‖ ≤ G*(δ^4+δ^3*θ) := conePair δ p k dp dμ entry path'
  have inc (i : ℕ) : (z (i+1)).1-(z i).1 = (r i+g i)-f i := by
    rw [eqn]
    dsimp only [r,g,f,referenceTangentError,tangentForce,step,Prod.fst_add]
    abel
  have both : (z (k+2)).1-(z k).1+(f k+f (k+1)) = (r k+r (k+1))+(g k+g (k+1)) := by
    rw [show (z (k+2)).1-(z k).1=((z (k+2)).1-(z (k+1)).1)+((z (k+1)).1-(z k).1) by abel,
      inc (k+1),inc k]
    abel
  rw [both]
  exact (norm_add_le ..).trans ((add_le_add rr gg).trans_eq (by ring))

#print axioms tangent_pair_prefix
end EoS.R5.Cone

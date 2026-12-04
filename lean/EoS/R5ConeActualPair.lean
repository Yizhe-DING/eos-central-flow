module
public import EoS.R5ConeCompactPair
public import EoS.R5ConeFlipMismatch

/- Goal: apply split-cone cancellation to the two consecutive remainder
values on the physical orbit. Progress: retain the summable stable entry
term. Next: combine with the odd cubic term of the reference gradient. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone
open Flat (Vec Pt)
open Set
variable {m q : ℕ}

theorem actual_remainder_pair (D : Cone.Data m q)
    (adm : SplitAdmissible D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A B : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ (p : Pt m q) k, 0 < δ → δ ≤ μ →
      ‖Flat.perp D.flat p.1 p.2‖ ≤ B*δ^2 →
      let z (j : ℕ) := (step D (δ^2))^[j] p
      (∀ j ≤ k, (z j).1 ∈ S ∧ ‖(z j).2‖ ≤ A*δ ∧ |D.flat.s (z j).1-2| ≤ A*δ) →
      ‖(D.remainder (δ^2) (z k)).1+(D.remainder (δ^2) (z (k+1))).1‖ ≤
        C*(δ^4+δ^3*(1-D.flat.gap)^k) := by
  obtain ⟨H,d,_,_,hd,slab⟩ := actual_stable_prefix D adm hs sub (B:=B) hA
  let R := max A H
  have ar : A ≤ R := le_max_left ..
  have hR := hA.trans ar
  obtain ⟨J,c,hJ,hc,move⟩ := Slaving.actual_expansion D adm hs sub hR
  obtain ⟨F,b,hF,hb,mismatch⟩ := Slaving.flip_mismatch_step D adm hs sub hR
  obtain ⟨E,v,hE,hv,layer⟩ := Slaving.actual_entry_layer D adm hs sub (B:=B) hA
  let M := max R (max J F)
  have rm : R ≤ M := le_max_left ..
  have jm : J ≤ M := (le_max_left ..).trans (le_max_right ..)
  have fm : F ≤ M := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨L,μ,hL,hμ,pair⟩ := compact_split_pair D.flat adm hs sub (hR.trans rm)
  refine ⟨L*(1+F+4*E),min (min d c) (min b (min v μ)),by positivity,by positivity,?_⟩
  intro δ p k dp dt entry z path
  obtain ⟨l,r⟩ := le_min_iff.mp dt
  obtain ⟨dd,dc⟩ := le_min_iff.mp l
  obtain ⟨db,du⟩ := le_min_iff.mp r
  obtain ⟨dv,dμ⟩ := le_min_iff.mp du
  let y := (z k).1
  let ξ := (z k).2
  let t := z (k+1)
  have eqn : t = step D (δ^2) (y,ξ) := Function.iterate_succ_apply' ..
  obtain ⟨yy,nx,sharp⟩ := path k le_rfl
  have wx := slab δ p k dp.le dd entry (fun i hi => ⟨(path i hi.le).1,(path i hi.le).2.1⟩)
  have wr := wx.trans (mul_le_mul_of_nonneg_right (show H ≤ R from le_max_right ..) (sq_nonneg δ))
  have xr := nx.trans (mul_le_mul_of_nonneg_right ar dp.le)
  have bstep := (move δ y ξ dp dc yy xr wr).1
  obtain ⟨hstep,perp⟩ := mismatch δ y ξ dp db yy xr wr (sharp.trans (mul_le_mul_of_nonneg_right ar dp.le))
  rw [← eqn] at bstep hstep perp
  let g := t.2-flip D.flat y ξ
  let u := t.1-y
  have est := pair δ y ξ u g dp.le dμ yy (xr.trans (mul_le_mul_of_nonneg_right rm dp.le))
    (wr.trans (mul_le_mul_of_nonneg_right rm (sq_nonneg δ))) (bstep.trans
      (mul_le_mul_of_nonneg_right jm (sq_nonneg δ))) (hstep.trans (mul_le_mul_of_nonneg_right fm (sq_nonneg δ)))
  have fst : y+u=t.1 := by dsimp [u]; abel
  have snd : flip D.flat y ξ+g=t.2 := by dsimp [g]; abel
  rw [fst,snd] at est
  let e := Slaving.error D (δ^2) (z k)
  let m := EntryLayer.memory (fun j => Slaving.linear D.flat (z j).1) (Slaving.error D (δ^2) p) k
  let θ := (1-D.flat.gap)^k
  obtain ⟨hm,he⟩ := layer δ p k dp dv entry path
  have en : ‖e‖ ≤ θ*(E*δ^2)+E*δ^3 := by
    have tr := norm_add_le m (e-m)
    rw [add_sub_cancel] at tr
    exact tr.trans (add_le_add hm he)
  have pg : ‖Flat.perp D.flat y g‖ ≤ F*δ^3+4*(θ*(E*δ^2)+E*δ^3) :=
    perp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left en (by norm_num : (0:ℝ) ≤ 4)))
  apply est.trans
  have mult := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pg dp.le) hL.le
  have θ0 : 0 ≤ θ := pow_nonneg (sub_nonneg.mpr D.flat.gap_le_one) _
  change _ ≤ L*(1+F+4*E)*(δ^4+δ^3*θ)
  nlinarith only [mult,mul_nonneg (mul_nonneg hL.le (add_nonneg zero_le_one hF.le))
    (mul_nonneg (pow_nonneg dp.le 3) θ0)]

#print axioms actual_remainder_pair
end EoS.R5.Cone

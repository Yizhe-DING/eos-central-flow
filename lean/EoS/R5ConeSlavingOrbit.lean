module
public import EoS.R5ConeEntryDefect
public import EoS.R5ConeInvariance

/- Target: isolate the entire initial stable transient on true bounded cone
orbits. Progress: combine the moving-graph defect with spectral contraction.
Next: use the geometric summability in the paired action law. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Slaving
open Flat (Vec Pt)
open Set
variable {m q : ℕ}

private theorem graph_size (D : Flat.Data m q) {S : Set (Vec m)} (hs : IsCompact S)
    (sub : S ⊆ D.openSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ S, ∀ x ε : ℝ, 0 ≤ ε →
      ‖graph D ε x y‖ ≤ C*(ε+x^2) := by
  obtain ⟨hc,hd⟩ := graph_coefficients D
  obtain ⟨J,c⟩ := hs.bddAbove_image ((hc.continuousOn.mono sub).norm)
  obtain ⟨N,d⟩ := hs.bddAbove_image ((hd.continuousOn.mono sub).norm)
  let C := max 1 (max J N)
  refine ⟨C,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro y hy x ε he
  have b1 : ‖graph D 0 1 y‖ ≤ C := (c (mem_image_of_mem _ hy)).trans ((le_max_left ..).trans (le_max_right ..))
  have b2 : ‖graph D 1 0 y‖ ≤ C := (d (mem_image_of_mem _ hy)).trans ((le_max_right ..).trans (le_max_right ..))
  rw [graph_decomposition]
  apply (norm_add_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x),abs_of_nonneg he]
  nlinarith only [mul_le_mul_of_nonneg_left b1 (sq_nonneg x),mul_le_mul_of_nonneg_left b2 he]

/-- On each bounded-amplitude, bounded-sharpness prefix of the actual map,
the entire O(δ²) entry mismatch is transported by the successive stable
linearizations and contracts geometrically. The remaining distance to the
explicit graph is uniformly O(δ³). Only the initial stable component is an
assumption. The aperture and all forcing constants are chosen beforehand. -/
theorem actual_entry_layer {mode : FiberBound} (D : Cone.Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A B : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ (p : Pt m q) n, 0 < δ → δ ≤ μ →
      ‖Flat.perp D.flat p.1 p.2‖ ≤ B*δ^2 →
      let z (j : ℕ) := (step D (δ^2))^[j] p
      (∀ j ≤ n, (z j).1 ∈ S ∧ ‖(z j).2‖ ≤ A*δ ∧ |D.flat.s (z j).1-2| ≤ A*δ) →
      let v := EntryLayer.memory (fun j => linear D.flat (z j).1) (error D (δ^2) p)
      ‖v n‖ ≤ (1-D.flat.gap)^n * (C*δ^2) ∧ ‖error D (δ^2) (z n)-v n‖ ≤ C*δ^3 := by
  obtain ⟨H,μ,_,hH,hμ,slab⟩ := actual_stable_prefix D adm hs sub (B:=B) hA
  let R := max A H
  have hR : 0 ≤ R := hA.trans (le_max_left ..)
  obtain ⟨J,c,hJ,hc,localDefect⟩ := graph_defect D adm hs sub hR
  obtain ⟨L,hL,gsize⟩ := graph_size D.flat hs sub
  let C := max (B+L*(1+A^2)) (J/D.flat.gap)
  have hc1 : B+L*(1+A^2) ≤ C := le_max_left ..
  have hc2 : J/D.flat.gap ≤ C := le_max_right ..
  have hC : 0 < C := (div_pos hJ D.flat.gap_pos).trans_le hc2
  refine ⟨C,min μ c,hC,lt_min hμ hc,?_⟩
  intro δ p n hd hsmall entry
  let z (j : ℕ) := (step D (δ^2))^[j] p
  dsimp only
  intro path
  have AR : A ≤ R := le_max_left ..
  have HR : H ≤ R := le_max_right ..
  have domain (j : ℕ) (hj : j ≤ n) : (z j).1 ∈ S := (path j hj).1
  have normal (j : ℕ) (hj : j ≤ n) : ‖(z j).2‖ ≤ R*δ :=
    (path j hj).2.1.trans (mul_le_mul_of_nonneg_right AR hd.le)
  have st (j : ℕ) (hj : j ≤ n) : ‖Flat.perp D.flat (z j).1 (z j).2‖ ≤ R*δ^2 := by
    have result := slab δ p j hd.le (le_min_iff.mp hsmall).1 entry (fun i hi =>
      ⟨domain i (hi.le.trans hj),(path i (hi.le.trans hj)).2.1⟩)
    exact result.trans (mul_le_mul_of_nonneg_right HR (sq_nonneg δ))
  have sharp (j : ℕ) (hj : j ≤ n) : |D.flat.s (z j).1-2| ≤ R*δ :=
    (path j hj).2.2.trans (mul_le_mul_of_nonneg_right AR hd.le)
  let lin (j : ℕ) := linear D.flat (z j).1
  let w (j : ℕ) := Flat.perp D.flat (z j).1 (z j).2
  let x (j : ℕ) := inner ℝ (D.flat.v (z j).1) (z j).2
  let g (j : ℕ) := graph D.flat (δ^2) (x j) (z j).1
  have contract (j : ℕ) (hj : j < n) : ‖lin j‖ ≤ 1-D.flat.gap :=
    linear_contraction _ _ (sub (domain j hj.le))
  have defect (j : ℕ) (hj : j < n) :
      ‖(w (j+1)-g (j+1))-lin j (w j-g j)‖ ≤ J*δ^3 := by
    have eqn : z (j+1)=step D (δ^2) (z j) := Function.iterate_succ_apply' ..
    change ‖error D (δ^2) (z (j+1))-lin j (error D (δ^2) (z j))‖ ≤ _
    rw [eqn]
    exact localDefect δ (z j).1 (z j).2 hd (le_min_iff.mp hsmall).2 (domain j hj.le)
      (normal j hj.le) (st j hj.le) (sharp j hj.le) (eqn ▸ domain (j+1) hj) (eqn ▸ normal (j+1) hj)
  have e0 : ‖error D (δ^2) p‖ ≤ C*δ^2 := by
    obtain ⟨hy,hx,_⟩ := path 0 (Nat.zero_le n)
    let a := inner ℝ (D.flat.v p.1) p.2
    have aa : |a| ≤ A*δ := (abs_real_inner_le_norm _ _).trans
      (by simpa [D.flat.unit p.1 (sub hy)] using hx)
    have a2 : a^2 ≤ A^2*δ^2 := by simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) aa 2
    have gs := gsize p.1 hy a (δ^2) (sq_nonneg _)
    apply (norm_sub_le _ _).trans
    apply (add_le_add entry gs).trans
    nlinarith only [mul_le_mul_of_nonneg_left a2 hL.le,mul_le_mul_of_nonneg_right hc1 (sq_nonneg δ)]
  have r := sub_nonneg.mpr D.flat.gap_le_one
  have driven := EntryLayer.driven_bound lin w g D.flat.gap_pos D.flat.gap_le_one hd.le hJ.le n contract defect
  have m := EntryLayer.memory_bound lin (error D (δ^2) p) r n contract
  refine ⟨m.trans (mul_le_mul_of_nonneg_left e0 (pow_nonneg r n)),driven.trans ?_⟩
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hc2 (pow_nonneg hd.le _)

#print axioms actual_entry_layer
end EoS.R5.Cone.Slaving

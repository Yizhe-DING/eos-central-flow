module
public import EoS.R5ConeStatement

/-! Compact uniformization of the three cone size bounds. No derivatives
or estimates outside the cone enter the proof. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone
open Flat (Vec Pt)
open Set
variable {m q : ℕ}

theorem compact_components {mode : FiberBound} (D : Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ δ y ξ, 0≤δ → δ≤μ → y∈S → ‖ξ‖≤A*δ →
    ‖Flat.perp D.flat y ξ‖ ≤ K*scale D.flat (δ^2) y ξ →
    let e := D.remainder (δ^2) (y,ξ)
    ‖e.1‖ ≤ C*δ^3 ∧ |inner ℝ (D.flat.v y) e.2| ≤ C*δ^4 ∧
      ‖Flat.perp D.flat y e.2‖ ≤ C*δ^3 := by
  let P (U : Set (Vec m)) := ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ δ y ξ, 0≤δ → δ≤μ → y∈U →
    ‖ξ‖≤A*δ → ‖Flat.perp D.flat y ξ‖ ≤ K*scale D.flat (δ^2) y ξ →
    let e := D.remainder (δ^2) (y,ξ)
    ‖e.1‖ ≤ C*δ^3 ∧ |inner ℝ (D.flat.v y) e.2| ≤ C*δ^4 ∧ ‖Flat.perp D.flat y e.2‖ ≤ C*δ^3
  change P S
  refine hs.induction_on (p:=P) ?_ ?_ ?_ ?_
  · exact ⟨1,1,one_pos,one_pos,fun _ _ _ _ _ h => False.elim h⟩
  · rintro U V incl ⟨C,r,hC,hr,H⟩
    exact ⟨C,r,hC,hr,fun δ y ξ hd ht hy => H δ y ξ hd ht (incl hy)⟩
  · rintro U V ⟨C,r,hC,hr,H⟩ ⟨J,s,hJ,hs',G⟩
    refine ⟨max C J,min r s,hC.trans_le (le_max_left ..),lt_min hr hs',?_⟩
    intro δ y ξ hd ht hy hn hw
    rcases hy with hy|hy
    · obtain ⟨t,c,w⟩ := H δ y ξ hd (le_min_iff.mp ht).1 hy hn hw
      exact ⟨t.trans (by gcongr; exact le_max_left ..),c.trans (by gcongr; exact le_max_left ..),
        w.trans (by gcongr; exact le_max_left ..)⟩
    · obtain ⟨t,c,w⟩ := G δ y ξ hd (le_min_iff.mp ht).2 hy hn hw
      exact ⟨t.trans (by gcongr; exact le_max_right ..),c.trans (by gcongr; exact le_max_right ..),
        w.trans (by gcongr; exact le_max_right ..)⟩
  · intro y hy
    obtain ⟨U,op,yU,inD,r,C,hr,hC,law⟩ := adm K hK y (sub hy)
    let L := 1+A
    have hl : 0<L := by dsimp [L]; linarith
    refine ⟨U,mem_nhdsWithin_of_mem_nhds (op.mem_nhds yU),
      C*(L^3+L^4),min 1 (r/L),by positivity,lt_min one_pos (div_pos hr hl),?_⟩
    intro δ z ξ hd ht hz hn hw
    have dr := (le_div_iff₀ hl).mp (le_min_iff.mp ht).2
    have d1 := (le_min_iff.mp ht).1
    have ds : δ^2 ≤ δ := by nlinarith [mul_nonneg hd (sub_nonneg.mpr d1)]
    have inside : InCone D.flat K r (δ^2) z ξ := by
      refine ⟨hn.trans ?_,sq_nonneg _,ds.trans ?_,hw⟩ <;> dsimp [L] at dr <;>
        nlinarith [mul_nonneg hA hd]
    have hb := law z hz ξ _ inside
    let l := scale D.flat (δ^2) z ξ
    have pos : 0 ≤ l := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hx : |inner ℝ (D.flat.v z) ξ| ≤ A*δ := (abs_real_inner_le_norm ..).trans
      (by rw [D.flat.unit z (inD hz),one_mul]; exact hn)
    have lim : l ≤ (L*δ)^2 := by
      have ax := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs] at ax
      dsimp [l,scale,L]
      nlinarith [mul_nonneg hA (sq_nonneg δ)]
    have ls : Real.sqrt l ≤ L*δ := (Real.sqrt_le_sqrt lim).trans_eq (Real.sqrt_sq (by positivity))
    have cub : C*l*Real.sqrt l ≤ C*(L^3+L^4)*δ^3 := by
      calc _ ≤ C*(L*δ)^2*(L*δ) := mul_le_mul (mul_le_mul_of_nonneg_left lim hC.le)
              ls (Real.sqrt_nonneg _) (by positivity)
           _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hC.le (pow_nonneg hl.le 4)) (pow_nonneg hd 3)]
    have quart : C*l^2 ≤ C*(L^3+L^4)*δ^4 := by
      calc _ ≤ C*((L*δ)^2)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos lim 2) hC.le
           _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hC.le (pow_nonneg hl.le 3)) (pow_nonneg hd 4)]
    exact ⟨hb.size.trans cub,hb.critical.trans quart,hb.stable.trans cub⟩

theorem compact_scaled_bounds {mode : FiberBound} (D : Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ δ y ξ, 0≤δ → δ≤μ → y∈S → ‖ξ‖≤A*δ →
    ‖Flat.perp D.flat y ξ‖ ≤ K*scale D.flat (δ^2) y ξ →
    ‖(D.remainder (δ^2) (y,ξ)).1‖ ≤ C*δ^3 ∧ ‖(D.remainder (δ^2) (y,ξ)).2‖ ≤ C*δ^3 := by
  obtain ⟨C,r,hC,hr,H⟩ := compact_components D adm hs sub hK hA
  refine ⟨2*C,min 1 r,by positivity,lt_min one_pos hr,?_⟩
  intro δ y ξ hd ht hy hn hw
  obtain ⟨t,c,w⟩ := H δ y ξ hd (le_min_iff.mp ht).2 hy hn hw
  let e := (D.remainder (δ^2) (y,ξ)).2
  have idn : e = Flat.perp D.flat y e + inner ℝ (D.flat.v y) e • D.flat.v y := by simp [Flat.perp]
  have bd := norm_add_le (Flat.perp D.flat y e) (inner ℝ (D.flat.v y) e • D.flat.v y)
  rw [← idn,norm_smul,Real.norm_eq_abs,D.flat.unit y (sub hy),mul_one] at bd
  have d4 : δ^4 ≤ δ^3 := by nlinarith [mul_nonneg (pow_nonneg hd 3) (sub_nonneg.mpr (le_min_iff.mp ht).1)]
  refine ⟨t.trans (by nlinarith [mul_nonneg hC.le (pow_nonneg hd 3)]),?_⟩
  exact bd.trans ((add_le_add w (c.trans (mul_le_mul_of_nonneg_left d4 hC.le))).trans_eq (by ring))

#print axioms compact_components
#print axioms compact_scaled_bounds
end EoS.R5.Cone

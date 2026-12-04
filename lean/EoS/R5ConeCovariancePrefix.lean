module
public import EoS.R5ConeInvariance
public import EoS.R5ConeCovarianceFlow
public import EoS.R5ConeSharpStep

/- Target: derive the finite-prefix controls used for physical normal
covariance from the bounded tracking conclusion on either cone class.
Progress: proofs below. Next: sum the sharpness law on moving windows. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Covariance
open Set
open Flat (Vec Pt)
variable {m q : ℕ}

abbrev orbit (D : Data m q) (ε : ℝ) (p : Pt m q) (k : ℕ) := (step D ε)^[k] p

private theorem physical_sharp_increment {mode : FiberBound} (D : Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {K : Set (Vec m)} (hk : IsCompact K)
    (hopen : K ⊆ D.flat.openSet) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C μ : ℝ, 1 ≤ C ∧ 0 < μ ∧ ∀ ε y ξ, 0 < ε → ε ≤ μ^2 → y ∈ K →
      ‖ξ‖ ≤ B*Real.sqrt ε → ‖Flat.perp D.flat y ξ‖ ≤ B*ε →
      let z := (step D ε (y,ξ)).1
      z ∈ D.flat.openSet ∧ |D.flat.s z-D.flat.s y-ε*Robust.b (reference D) y+(inner ℝ (D.flat.v y) ξ)^2*(Robust.slope (reference D) y)^2/2|
        ≤ C*(Real.sqrt ε)^3 := by
  obtain ⟨C,μ,hC,hμ,law⟩ := Cone.sharp_increment D adm hk hopen hB
  refine ⟨C,μ,hC,hμ,?_⟩
  intro ε y ξ he ht hy hn hp
  let δ := Real.sqrt ε
  have hd : 0 < δ := Real.sqrt_pos.mpr he
  have sq : δ^2 = ε := Real.sq_sqrt he.le
  have ht' : δ ≤ μ := Real.sqrt_le_iff.mpr ⟨hμ.le,ht⟩
  let x := inner ℝ (D.flat.v y) ξ
  let a := x/δ
  let w := ε⁻¹ • Flat.perp D.flat y ξ
  have ha : |a| ≤ B := by
    rw [show |a| = |x|/δ by simp [a,abs_div,abs_of_pos hd]]
    apply (div_le_iff₀ hd).mpr
    exact (abs_real_inner_le_norm _ _).trans (by simpa [D.flat.unit y (hopen hy)] using hn)
  have hw : ‖w‖ ≤ B := by
    rw [show ‖w‖ = ‖Flat.perp D.flat y ξ‖/ε by simp [w,norm_smul,Real.norm_eq_abs,abs_of_pos he,div_eq_inv_mul]]
    exact (div_le_iff₀ he).mpr hp
  have amp : δ*a = x := by dsimp [a]; field_simp
  have split : δ • (a • D.flat.v y) + δ^2 • w = ξ := by
    rw [smul_smul,amp,sq,show ε • w = Flat.perp D.flat y ξ by simp [w,smul_smul,he.ne']]
    dsimp [Flat.perp,x]
    abel
  have H := law δ y a w hd.le ht' hy ha hw
  dsimp only at H
  rwa [split,sq,amp] at H

private theorem bounded_on_arc {mode : FiberBound}
    (track : TrackingBoundedStatement (fun D => AdmissibleFor mode D.flat D.remainder)) (hm : 1 ≤ m)
    (D : Data m q) (adm : AdmissibleFor mode D.flat D.remainder) {T : ℝ} {Y : ℝ → Vec m} (hT : 0 ≤ T) (flow : Flow D T Y)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ ε E p, 0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M →
      Flat.Entry D.flat B ε E (Y 0) p → ∀ j : ℕ, j*ε ≤ T →
      ‖(orbit D ε p j).1-Y (j*ε)‖ + ‖(orbit D ε p j).2‖ ≤ A*Real.sqrt ε := by
  obtain ⟨C,μ,hC,hμ,law⟩ := track m q hm D adm T Y hT flow B M hB hM
  refine ⟨C*Real.sqrt (1+M),μ,by positivity,hμ,?_⟩
  intro ε E p he hsmall hE hEM entry j hj
  have both := (law ε E p he hsmall hE hEM entry j hj).2
  rw [Real.sqrt_mul he.le] at both
  calc
    _ ≤ C*(Real.sqrt ε*Real.sqrt (1+E)) := both
    _ ≤ C*(Real.sqrt ε*Real.sqrt (1+M)) := by gcongr
    _ = _ := by ring

/-- Uniform tracking, stable contraction, and the one-step sharpness law on the full prefix. -/
abbrev PrefixBounds (D : Data m q) (T : ℝ) (Y : ℝ → Vec m) (B M : ℝ) : Prop :=
    ∃ (K : Set (Vec m)) (A μ : ℝ), IsCompact K ∧ K ⊆ D.flat.openSet ∧
      (∀ t ∈ Icc 0 T, Y t ∈ K) ∧ 0 < A ∧ 0 < μ ∧ μ ≤ 1 ∧
      ∀ ε E p, 0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M → Flat.Entry D.flat B ε E (Y 0) p →
        ∀ j : ℕ, j*ε ≤ T → let z := orbit D ε p j
          z.1 ∈ K ∧ ‖z.1-Y (j*ε)‖ ≤ A*Real.sqrt ε ∧ ‖z.2‖ ≤ A*Real.sqrt ε ∧
          ‖Flat.perp D.flat z.1 z.2‖ ≤ A*ε ∧
          |D.flat.s (orbit D ε p (j+1)).1 - D.flat.s z.1 - ε*Robust.b (reference D) z.1 +
            (inner ℝ (D.flat.v z.1) z.2)^2*(Robust.slope (reference D) z.1)^2/2| ≤ A*(Real.sqrt ε)^3

/-- All estimates refer to the unmodified GD orbit, uniformly up to the end of
the given reference arc. The sharpness law also supplies the very next value. -/
theorem controlled_prefix_bounded {mode : FiberBound}
    (track : TrackingBoundedStatement (fun D => AdmissibleFor mode D.flat D.remainder)) (hm : 1 ≤ m) (D : Data m q) (adm : AdmissibleFor mode D.flat D.remainder) {T : ℝ}
    {Y : ℝ → Vec m} (hT : 0 ≤ T) (flow : Flow D T Y) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    PrefixBounds D T Y B M := by
  obtain ⟨K,hK,sub,R,hR,tube⟩ := compact_tube D flow
  obtain ⟨H,μ₀,hH,hμ₀,trackB⟩ := bounded_on_arc track hm D adm hT flow hB hM
  obtain ⟨S,μ₁,_,_,hμ₁,stab⟩ := actual_stable_prefix D adm hK sub (B:=B) hH.le
  let P := max H S
  have hHP : H ≤ P := le_max_left ..
  have hSP : S ≤ P := le_max_right ..
  obtain ⟨J,b,hJ,hb,inc⟩ := physical_sharp_increment D adm hK sub P (hH.le.trans hHP)
  let A := max P J
  have hPA : P ≤ A := le_max_left ..
  have hJA : J ≤ A := le_max_right ..
  let μ := min 1 (min μ₀ (min (μ₁^2) (min ((R/H)^2) (b^2))))
  refine ⟨K,A,μ,hK,sub,fun t ht => tube t ht _ (by simpa using hR.le),hH.trans_le (hHP.trans hPA),
    by dsimp [μ]; positivity,min_le_left ..,?_⟩
  intro ε E p he hsmall hE heM entry j hj
  have mins := le_min_iff.mp (le_min_iff.mp hsmall).2
  have mins' := le_min_iff.mp mins.2
  have scales := le_min_iff.mp mins'.2
  have size := trackB ε E p he mins.1 hE heM entry
  have rad : H*Real.sqrt ε ≤ R := by
    have sqrt := Real.sqrt_le_iff.mpr (And.intro (le_of_lt (div_pos hR hH)) scales.1)
    linarith [(le_div_iff₀ hH).mp sqrt]
  have localize (i : ℕ) (hi : i*ε ≤ T) : (orbit D ε p i).1 ∈ K ∧
      ‖(orbit D ε p i).1-Y (i*ε)‖ ≤ H*Real.sqrt ε ∧ ‖(orbit D ε p i).2‖ ≤ H*Real.sqrt ε := by
    have both := size i hi
    have hpos := norm_nonneg ((orbit D ε p i).2)
    have dpos := norm_nonneg ((orbit D ε p i).1-Y (i*ε))
    have ds : ‖(orbit D ε p i).1-Y (i*ε)‖ ≤ H*Real.sqrt ε := by linarith
    exact ⟨tube _ ⟨by positivity,hi⟩ _ (ds.trans rad),ds,by linarith⟩
  obtain ⟨mem,dy,norm⟩ := localize j hj
  have sq : (Real.sqrt ε)^2 = ε := Real.sq_sqrt he.le
  have sc := stab (Real.sqrt ε) p j (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr ⟨hμ₁.le,mins'.1⟩)
    (sq.symm ▸ entry.2.2.1) (fun i hi => by
    rw [sq]
    have it : (i:ℝ) ≤ j := by exact_mod_cast hi.le
    obtain ⟨m,_,n⟩ := localize i ((mul_le_mul_of_nonneg_right it he.le).trans hj)
    exact ⟨m,n⟩)
  rw [sq] at sc
  let z := orbit D ε p j
  have hnp : ‖z.2‖ ≤ P*Real.sqrt ε := norm.trans (mul_le_mul_of_nonneg_right hHP (Real.sqrt_nonneg _))
  have hsp : ‖Flat.perp D.flat z.1 z.2‖ ≤ P*ε := sc.trans (mul_le_mul_of_nonneg_right hSP he.le)
  have law := (inc ε z.1 z.2 he scales.2 mem hnp hsp).2
  have eqn : orbit D ε p (j+1) = step D ε z := Function.iterate_succ_apply' ..
  rw [eqn]
  exact ⟨mem,dy.trans (mul_le_mul_of_nonneg_right (hHP.trans hPA) (Real.sqrt_nonneg _)),
    hnp.trans (mul_le_mul_of_nonneg_right hPA (Real.sqrt_nonneg _)),hsp.trans (mul_le_mul_of_nonneg_right hPA he.le),
    law.trans (mul_le_mul_of_nonneg_right hJA (pow_nonneg (Real.sqrt_nonneg _) _))⟩

#print axioms controlled_prefix_bounded
end EoS.R5.Cone.Covariance

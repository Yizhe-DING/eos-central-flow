module
public import EoS.R5RobustStatement
public import EoS.R5FlatCovarianceTube
public import EoS.R5FlatCovarianceStable
public import EoS.R5FlatSharpIncrement

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Covariance
open Set
variable {m q : ℕ}

/- R5-02 §7. Uniform bounded-depth control suffices for the covariance prefix. -/

/-- Restrict the logarithmic-depth law to an arbitrary fixed bounded range. -/
theorem bounded_of_tracking (track : TrackingStatement) : TrackingBoundedStatement := by
  intro m q hm D T Y hT flow B M hB hM
  obtain ⟨C,μ,hC,hμ,law⟩ := track m q hm D T Y hT flow B 1 hB (by norm_num) (by norm_num)
  refine ⟨C,min μ (Real.exp (-M)),hC,lt_min hμ (Real.exp_pos _),?_⟩
  intro ε E p he hsmall hE hEM entry
  have log := Real.log_le_log he (le_min_iff.mp hsmall).2
  rw [Real.log_exp] at log
  have depth : E ≤ 1 * Real.log (1/ε) := by
    rw [Real.log_div one_ne_zero he.ne',Real.log_one]; linarith
  exact law ε E p he (le_min_iff.mp hsmall).1 hE depth entry

private theorem bounded_on_arc (track : TrackingBoundedStatement) (hm : 1 ≤ m)
    (D : Data m q) {T : ℝ} {Y : ℝ → Vec m} (hT : 0 ≤ T) (flow : Flow D T Y)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ ε E p, 0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M →
      Entry D B ε E (Y 0) p → ∀ j : ℕ, j*ε ≤ T →
      ‖(orbit D ε p j).1-Y (j*ε)‖ + ‖(orbit D ε p j).2‖ ≤ A*Real.sqrt ε := by
  obtain ⟨C,μ,hC,hμ,law⟩ := track m q hm D T Y hT flow B M hB hM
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
    ∃ (K : Set (Vec m)) (A μ : ℝ), IsCompact K ∧ K ⊆ D.openSet ∧
      (∀ t ∈ Icc 0 T, Y t ∈ K) ∧ 0 < A ∧ 0 < μ ∧ μ ≤ 1 ∧
      ∀ ε E p, 0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M → Entry D B ε E (Y 0) p →
        ∀ j : ℕ, j*ε ≤ T → let z := orbit D ε p j
          z.1 ∈ K ∧ ‖z.1-Y (j*ε)‖ ≤ A*Real.sqrt ε ∧ ‖z.2‖ ≤ A*Real.sqrt ε ∧
          ‖perp D z.1 z.2‖ ≤ A*ε ∧
          |D.s (orbit D ε p (j+1)).1 - D.s z.1 - ε*b D z.1 +
            (inner ℝ (D.v z.1) z.2)^2*(slope D z.1)^2/2| ≤ A*(Real.sqrt ε)^3

/-- All estimates refer to the unmodified GD orbit, uniformly up to the end of
the given reference arc. The sharpness law also supplies the very next value. -/
theorem controlled_prefix_bounded (track : TrackingBoundedStatement) (hm : 1 ≤ m) (D : Data m q) {T : ℝ}
    {Y : ℝ → Vec m} (hT : 0 ≤ T) (flow : Flow D T Y) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    PrefixBounds D T Y B M := by
  obtain ⟨K,hK,sub,R,hR,tube⟩ := compact_tube D flow
  obtain ⟨H,μ₀,hH,hμ₀,trackB⟩ := bounded_on_arc track hm D hT flow hB hM
  obtain ⟨S,μ₁,hS,hμ₁,stab⟩ := stable_prefix D hK sub H B hH
  let P := max H S
  have hHP : H ≤ P := le_max_left ..
  have hSP : S ≤ P := le_max_right ..
  obtain ⟨J,hJ,inc⟩ := SharpStep.physical_sharp_increment D hK sub P
  let A := max P J
  have hPA : P ≤ A := le_max_left ..
  have hJA : J ≤ A := le_max_right ..
  let μ := min 1 (min μ₀ (min μ₁ (min ((R/H)^2) ((1/J)^2))))
  have hJp : 0 < J := by linarith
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
  have sc := stab ε p j he mins'.1 entry.2.2.1 (fun i hi => by
    have it : (i:ℝ) ≤ j := by exact_mod_cast hi.le
    obtain ⟨m,_,n⟩ := localize i ((mul_le_mul_of_nonneg_right it he.le).trans hj)
    exact ⟨m,n⟩)
  let z := orbit D ε p j
  have hnp : ‖z.2‖ ≤ P*Real.sqrt ε := norm.trans (mul_le_mul_of_nonneg_right hHP (Real.sqrt_nonneg _))
  have hsp : ‖perp D z.1 z.2‖ ≤ P*ε := sc.trans (mul_le_mul_of_nonneg_right hSP he.le)
  have law := (inc ε z.1 z.2 he scales.2 mem hnp hsp).2
  have eqn : orbit D ε p (j+1) = gd D ε z := Function.iterate_succ_apply' ..
  rw [eqn]
  exact ⟨mem,dy.trans (mul_le_mul_of_nonneg_right (hHP.trans hPA) (Real.sqrt_nonneg _)),
    hnp.trans (mul_le_mul_of_nonneg_right hPA (Real.sqrt_nonneg _)),hsp.trans (mul_le_mul_of_nonneg_right hPA he.le),
    law.trans (mul_le_mul_of_nonneg_right hJA (pow_nonneg (Real.sqrt_nonneg _) _))⟩

/-- The original deep-tracking entry point, specialized through bounded depth. -/
theorem controlled_prefix (track : TrackingStatement) (hm : 1 ≤ m) (D : Data m q) {T : ℝ}
    {Y : ℝ → Vec m} (hT : 0 ≤ T) (flow : Flow D T Y) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    PrefixBounds D T Y B M :=
  controlled_prefix_bounded (bounded_of_tracking track) hm D hT flow hB hM

#print axioms controlled_prefix_bounded
#print axioms controlled_prefix
end EoS.R5.Flat.Covariance

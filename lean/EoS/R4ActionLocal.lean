module

public import EoS.R4ActionDefect
@[expose] public section
noncomputable section
namespace EoS.R4.Action

open EoS.R3.Action Set Filter
open scoped ContDiff Topology

theorem polynomial_local : LocalStatement := by
  intro lam h φ ψ
  let C := 3*φ
  let D := 4*ψ
  let U := domain lam h C D
  obtain ⟨R,sR,transport⟩ := homological 1 lam h φ ψ 0 one_ne_zero
  let corr := correction R C
  refine ⟨corr,?_⟩
  intro K hK
  let S : Set Phase := Icc (-Real.exp K,-K) (Real.exp K,K) ∩ {p | Real.exp (-K) ≤ |p.1|}
  have compactS : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_fst.abs)
  have nonzero (p : Phase) (hS : p ∈ S) : p.1 ≠ 0 :=
    abs_pos.mp ((Real.exp_pos _).trans_le hS.2)
  have memS (p : Phase) (hn : p.1 ≠ 0) (hl : |Real.log p.1| ≤ K) (hp : |p.2| ≤ K) : p ∈ S := by
    obtain ⟨a,b⟩ := abs_le.mp hl
    have low := Real.exp_le_exp.mpr a
    have high := Real.exp_le_exp.mpr b
    rw [Real.exp_log_eq_abs hn] at low high
    exact ⟨⟨⟨(abs_le.mp high).1,(abs_le.mp hp).1⟩,(abs_le.mp high).2,(abs_le.mp hp).2⟩,low⟩
  have inside (p : Phase) (hs : p ∈ S) := domain_zero lam h C D p (nonzero p hs)
  have op := domain_open lam h C D
  let g (y : Param) := pair lam h C D y.1 y.2
  let s (y : Param) := scaled lam h C D y.1 y.2
  have sg : ContDiffOn ℝ ∞ g U := by unfold g pair scaled; fun_prop
  have ss : ContDiffOn ℝ ∞ s U := by unfold s scaled; fun_prop
  have nz₀ : ∀ y ∈ U, y.2.1 ≠ 0 := fun _ h => h.1
  have nz₁ : ∀ y ∈ U, (s y).1 ≠ 0 := fun _ h => h.2.1
  have nz₂ : ∀ y ∈ U, (g y).1 ≠ 0 := fun _ h => h.2.2
  let near (y : Param) := oscArea (s y)-oscArea y.2
  have ns : ContDiffOn ℝ ∞ near U := (smooth_area ss nz₁).sub (smooth_area contDiffOn_snd nz₀)
  obtain ⟨N,hN,bn⟩ := compact_flat op compactS inside ns 1 (by
    intro p hp j hj
    have h0 : j=0 := by omega
    subst j
    simp [timeJet,near,s,scaled,oscArea,frame,Real.log_neg_eq_log])
  obtain ⟨J,hJ,bj⟩ := compact_flat op compactS inside (smooth_corr sg nz₂ sR C) 0 (by omega)
  obtain ⟨B,hB,bb⟩ := compact_flat op compactS inside (smooth_corr contDiffOn_snd nz₀ sR C) 0 (by omega)
  obtain ⟨F,hF,bf⟩ := compact_flat op compactS inside (defect_smooth lam h C D sR) 3
    (fun p hp j hj => defect_flat lam h φ ψ sR transport p (nonzero p hp) j hj)
  let L := max (max N J) (max B F)
  have nL : N ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have jL : J ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have bL : B ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have fL : F ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,hN.trans nL,?_⟩
  intro t ht htL p hn hl hp
  have hs := memS p hn hl hp
  have test {A : ℝ} (hA : 1 ≤ A) (rel : A ≤ L) : t ≤ 1/A :=
    htL.trans (one_div_le_one_div_of_le (by linarith) rel)
  obtain ⟨hd,near'⟩ := bn t p ht.le (test hN nL) hs
  have d := (bf t p ht.le (test hF fL) hs).2
  have c₀ := (bb t p ht.le (test hB bL) hs).2
  have c₂ := (bj t p ht.le (test hJ jL) hs).2
  have kr : normalizedRate lam h C D=2*(1-lam/2+8*ψ-18*φ^2)-h := by dsimp [normalizedRate,C,D]; ring
  dsimp only [defect] at d
  rw [kr] at d
  refine ⟨hd.2.1,hd.2.2,?_,?_,?_,?_⟩
  · simpa only [pow_zero,mul_one] using c₀.trans (mul_le_mul_of_nonneg_right bL (show 0≤t^0 by positivity))
  · simpa only [pow_zero,mul_one] using c₂.trans (mul_le_mul_of_nonneg_right jL (show 0≤t^0 by positivity))
  · simpa only [pow_one] using near'.trans (mul_le_mul_of_nonneg_right nL (show 0≤t^1 by positivity))
  · exact d.trans (mul_le_mul_of_nonneg_right fL (by positivity))

example : type_of% polynomial_local = LocalStatement := rfl
#print axioms polynomial_local
end EoS.R4.Action

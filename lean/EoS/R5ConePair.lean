module
public import EoS.R5ConeStatement
import Mathlib.Analysis.Calculus.MeanValue

/-! Pair cancellation on cone slices. A straight comparison in the fiber is
followed by a base comparison; both paths may use an enlarged cone. The
stable mismatch is retained, so entries with a transient are included. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone
open Flat (Vec Pt)
open Set
variable {m q : ℕ}

private theorem interval_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {b : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∃ d : E, HasDerivWithinAt f d (Icc 0 1) t ∧ ‖d‖ ≤ b) :
    ‖f 1 - f 0‖ ≤ b := by
  classical
  choose! d hd hb using h
  convert (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) using 1
  simp

/-- Anisotropic operator estimate for one arbitrary fiber displacement. -/
theorem split_apply {D : Flat.Data m q} {y : Vec m} (hy : y ∈ D.openSet)
    {C weight : ℝ} {L : Vec (q+1) →L[ℝ] Vec m}
    (h : FiberBound.holds .split D y C weight L) (v : Vec (q+1)) :
    ‖L v‖ ≤ C*weight*|inner ℝ (D.v y) v| +
      C*Real.sqrt weight*‖Flat.perp D y v‖ := by
  let a := inner ℝ (D.v y) v
  let w := Flat.perp D y v
  have orth : inner ℝ (D.v y) w = 0 := by simp [w,Flat.perp,inner_sub_right,real_inner_smul_right,D.unit y hy]
  have dec : a • D.v y + w = v := by simp [w,Flat.perp,a]
  calc
    ‖L v‖ = ‖a • L (D.v y) + L w‖ := by rw [← L.map_smul,← L.map_add,dec]
    _ ≤ ‖a • L (D.v y)‖ + ‖L w‖ := norm_add_le .. 
    _ ≤ _ := by
      rw [norm_smul,Real.norm_eq_abs,mul_comm (C*weight)]
      exact add_le_add (mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)) (h.2 _ orth)

/-- Integrate the frozen bounds. The stable entrance mismatch appears
linearly with weight δ; the formula applies before the stable transient dies. -/
theorem pair_on_segments {D : Flat.Data m q} {ρ : ℝ → Pt m q → Pt m q}
    {V : Set (Vec m)} {K r C ε δ : ℝ} {y b : Vec m} {ξ h : Vec (q+1)}
    (hy : y ∈ D.openSet) (hV : y ∈ V) (hc : 0 ≤ C) (hd : 0 ≤ δ)
    (bounds : ∀ z ∈ V, ∀ η, InCone D K r ε z η → PointBounds .split D ρ V K r C ε z η)
    (start : InCone D K r ε y ξ) (small : scale D ε y ξ ≤ δ^2)
    (fiber : ∀ t ∈ Icc (0:ℝ) 1, let η := flip D y ξ + t • h
      InCone D K r ε y η ∧ scale D ε y η ≤ δ^2)
    (base : ∀ t ∈ Icc (0:ℝ) 1, let z := y + t • b
      z ∈ V ∧ InCone D K r ε z (flip D y ξ + h) ∧ scale D ε z (flip D y ξ + h) ≤ δ^2) :
    ‖(ρ ε (y,ξ)).1 + (ρ ε (y+b,flip D y ξ+h)).1‖ ≤
      C*δ^4 + (C*δ^2*|inner ℝ (D.v y) h| + C*δ*‖Flat.perp D y h‖) + C*δ^3*‖b‖ := by
  let η := flip D y ξ
  have root {a : ℝ} (ha : a ≤ δ^2) : Real.sqrt a ≤ δ :=
    (Real.sqrt_le_sqrt ha).trans_eq (Real.sqrt_sq hd)
  have fcmp : ‖(ρ ε (y,η+h)).1 - (ρ ε (y,η)).1‖ ≤
      C*δ^2*|inner ℝ (D.v y) h| + C*δ*‖Flat.perp D y h‖ := by
    let path := fun t : ℝ => η+t • h
    have H := @interval_increment _ _ _ (fun t => (ρ ε (y,path t)).1)
    have map : MapsTo path (Icc 0 1) {v | InCone D K r ε y v} := fun t ht => (fiber t ht).1
    have inc := H (b:=C*δ^2*|inner ℝ (D.v y) h| + C*δ*‖Flat.perp D y h‖) (by
      intro t ht
      obtain ⟨L,der,bound⟩ := (bounds y hV _ (map ht)).fiber
      have dp : HasDerivAt path h t := by
        simpa [path,Pi.add_def] using ((hasDerivAt_const t η).add ((hasDerivAt_id t).smul_const h))
      refine ⟨_,der.comp_hasDerivWithinAt t dp.hasDerivWithinAt map,?_⟩
      exact (split_apply hy bound h).trans (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fiber t ht).2 hc) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (root (fiber t ht).2) hc) (norm_nonneg _))))
    simpa [path] using inc
  have bcmp : ‖(ρ ε (y+b,η+h)).1 - (ρ ε (y,η+h)).1‖ ≤ C*δ^3*‖b‖ := by
    let path := fun t : ℝ => y+t • b
    have map : MapsTo path (Icc 0 1) {z | z ∈ V ∧ InCone D K r ε z (η+h)} :=
      fun t ht => ⟨(base t ht).1,(base t ht).2.1⟩
    have inc := @interval_increment _ _ _ (fun t => (ρ ε (path t,η+h)).1) (C*δ^3*‖b‖) (by
      intro t ht
      obtain ⟨L,der,bound⟩ := (bounds _ (map ht).1 _ (map ht).2).base
      have dp : HasDerivAt path b t := by
        simpa [path,Pi.add_def] using ((hasDerivAt_const t y).add ((hasDerivAt_id t).smul_const b))
      refine ⟨_,der.comp_hasDerivWithinAt t dp.hasDerivWithinAt map,?_⟩
      apply (L.le_opNorm b).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg b)
      have s := (base t ht).2.2
      calc ‖L‖ ≤ _ := bound
           _ ≤ C*δ^2*δ := mul_le_mul (mul_le_mul_of_nonneg_left s hc) (root s)
               (Real.sqrt_nonneg _) (mul_nonneg hc (sq_nonneg _))
           _ = _ := by ring)
    simpa [path] using inc
  have p := (bounds y hV _ start).parity
  have pos : 0 ≤ scale D ε y ξ := add_nonneg start.2.1 (sq_nonneg _)
  have cp : ‖(ρ ε (y,ξ)).1 + (ρ ε (y,η)).1‖ ≤ C*δ^4 := by
    convert p.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos small 2) hc) using 1
    ring
  calc
    _ = ‖((ρ ε (y,ξ)).1 + (ρ ε (y,η)).1) +
        ((ρ ε (y,η+h)).1-(ρ ε (y,η)).1) +
        ((ρ ε (y+b,η+h)).1-(ρ ε (y,η+h)).1)‖ := by dsimp [η]; congr 1; abel
    _ ≤ _ := (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add cp fcmp)) bcmp)

#print axioms split_apply
#print axioms pair_on_segments
end EoS.R5.Cone

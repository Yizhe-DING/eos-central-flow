module

public import EoS.R4ActionLocalStatement
@[expose] public section
noncomputable section
namespace EoS.R4.Action

open Set Filter
open scoped Topology ContDiff

abbrev Param := ℝ × Phase

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def timeJet (n : ℕ) (g : (ℝ × P) → ℝ) : (ℝ × P) → ℝ :=
  match n with
  | 0 => g
  | k+1 => fun y => fderiv ℝ (timeJet k g) y ((1:ℝ), (0:P))

theorem timeJet_smooth {U : Set (ℝ × P)} (hu : IsOpen U) {g : (ℝ × P) → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) : ContDiffOn ℝ ∞ (timeJet n g) U := by
  induction n with
  | zero => exact hg
  | succ k ih =>
    exact (ih.fderiv_of_isOpen hu (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem timeJet_deriv {U : Set (ℝ × P)} (hu : IsOpen U) {g : (ℝ × P) → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) (s : ℝ) (p : P) (hs : (s,p) ∈ U) :
    HasDerivAt (fun r => timeJet n g (r,p)) (timeJet (n+1) g (s,p)) s := by
  have hf := ((timeJet_smooth hu hg n).contDiffAt (hu.mem_nhds hs)).differentiableAt (by simp)
  have curve := (hasDerivAt_id s).prodMk (hasDerivAt_const s p)
  simpa only [timeJet, Function.comp_def, id_eq] using hf.hasFDerivAt.comp_hasDerivAt s curve

/-- Uniform Taylor estimate transverse to a compact family of initial points.
Only smoothness on an open neighbourhood of the compact zero slice is needed. -/
theorem compact_flat {g : (ℝ × P) → ℝ} {U : Set (ℝ × P)} {K : Set P}
    (hu : IsOpen U) (hk : IsCompact K) (sub : ∀ p ∈ K, ((0:ℝ),p) ∈ U)
    (hg : ContDiffOn ℝ ∞ g U) (n : ℕ)
    (hflat : ∀ p ∈ K, ∀ j < n, timeJet j g (0,p) = 0) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t p, 0 ≤ t → t ≤ 1/L → p ∈ K → (t,p) ∈ U ∧ |g (t,p)| ≤ L*t^n := by
  have sub' : ({(0:ℝ)} : Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨s,p⟩ ⟨hs,hp⟩
    change s=0 at hs
    subst s
    exact sub p hp
  obtain ⟨u,v,uo,_,hu0,hkv,huv⟩ := generalized_tube_lemma isCompact_singleton hk hu sub'
  obtain ⟨d,hd,ball⟩ := Metric.mem_nhds_iff.mp (uo.mem_nhds (hu0 (mem_singleton 0)))
  let T := d/2
  have hT : 0 < T := by dsimp [T]; positivity
  have inc : Icc 0 T ×ˢ K ⊆ U := by
    rintro ⟨s,p⟩ ⟨hs,hp⟩
    apply huv
    refine ⟨ball ?_,hkv hp⟩
    rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    exact hs.2.trans_lt (by dsimp [T]; linarith)
  have hcyl : IsCompact (Icc 0 T ×ˢ K) := isCompact_Icc.prod hk
  obtain ⟨B,hB⟩ := hcyl.bddAbove_image (((timeJet_smooth hu hg n).continuousOn.abs).mono inc)
  let L := max 1 (max T⁻¹ B)
  have hL : 1 ≤ L := le_max_left _ _
  have small : 1/L ≤ T := by
    rw [one_div, inv_le_comm₀ (by linarith) hT]
    exact (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨L,hL,?_⟩
  intro t p ht htL hp
  have st := htL.trans small
  have mem (s : ℝ) (hs : s ∈ Icc 0 t) : (s,p) ∈ U := inc ⟨⟨hs.1,hs.2.trans st⟩,hp⟩
  refine ⟨mem t ⟨ht,le_rfl⟩,?_⟩
  have go (k j : ℕ) (eq : j+k=n) (s : ℝ) (hs : s ∈ Icc 0 t) :
      |timeJet j g (s,p)| ≤ L*s^k := by
    induction k generalizing j s with
    | zero =>
      simp only [Nat.add_zero] at eq
      subst j
      have hh := hB (Set.mem_image_of_mem (fun y => |timeJet n g y|)
        (show (s,p) ∈ Icc 0 T ×ˢ K from ⟨⟨hs.1,hs.2.trans st⟩,hp⟩))
      simpa only [pow_zero,mul_one] using hh.trans (show B ≤ L from (le_max_right _ _).trans (le_max_right _ _))
    | succ k ih =>
      have hz := hflat p hp j (by omega)
      have hd' (r : ℝ) (hr : r ∈ Icc 0 s) := timeJet_deriv hu hg j r p (mem r ⟨hr.1,hr.2.trans hs.2⟩)
      have hb (r : ℝ) (hr : r ∈ Icc 0 s) : |timeJet (j+1) g (r,p)| ≤ L*s^k :=
        (ih (j+1) (by omega) r ⟨hr.1,hr.2.trans hs.2⟩).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 k) (by linarith))
      have q := (convex_Icc 0 s).norm_image_sub_le_of_norm_deriv_le
        (fun r hr => (hd' r hr).differentiableAt)
        (fun r hr => by rw [(hd' r hr).deriv,Real.norm_eq_abs]; exact hb r hr)
        (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
      simpa [Real.norm_eq_abs,hz,abs_of_nonneg hs.1,pow_succ,mul_assoc] using q
  exact go n 0 (by omega) t ⟨ht,le_rfl⟩

end EoS.R4.Action

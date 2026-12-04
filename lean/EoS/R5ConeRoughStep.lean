module
public import EoS.R5ConeFlipMismatch
public import EoS.R5ConePhasePrefix

/-! Goal: estimate a single step before any exit check at its endpoint.
Progress: comparison of physical amplitude with the full normal norm, and
quadratic variations. Next: use the action cap to continue the prefix. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Confinement
open Flat (Vec Pt)
open Set Critical
variable {m q : ℕ}

private theorem amplitude_eq (D : Flat.Data m q) (ε : ℝ) (p : Pt m q) :
    Flat.amplitude D ε p =
      |inner ℝ (D.v p.1) p.2 - ε*phaseCenter D p.1| := by
  have t : inner ℝ (D.v p.1) (Flat.grad (fun x => D.h (p.1,x)) 0) = tilt D p.1 := by
    rw [real_inner_comm,Flat.grad_pairing]; rfl
  dsimp only [Flat.amplitude,phaseCenter]
  rw [t]; congr 1; ring

theorem physical_amplitude (D : Flat.Data m q) {δ : ℝ} (hd : 0<δ) (p : Pt m q) :
    |phaseAmplitude D δ p| = Flat.amplitude D (δ^2) p / δ := by
  rw [amplitude_eq,← abs_of_pos hd,←abs_div]
  congr 1
  unfold phaseAmplitude
  rw [abs_of_pos hd]
  field_simp [hd.ne']

/-- On a slaved cone a centered physical amplitude and the entire normal
norm differ only on the quadratic scale, including at the first iterate. -/
theorem amplitude_norm (D : Flat.Data m q) {S : Set (Vec m)} (hs : IsCompact S) (sub : S ⊆ D.openSet) :
    ∃ F : ℝ, 1 ≤ F ∧ ∀ ε y ξ, 0≤ε → y∈S →
      |Flat.amplitude D ε (y,ξ)-‖ξ‖| ≤ F*ε+‖Flat.perp D y ξ‖ := by
  obtain ⟨F,hF,b⟩ := signed_field_bounds D hs sub
  refine ⟨F,hF,?_⟩
  intro ε y ξ he hy
  let x := inner ℝ (D.v y) ξ
  have β := (b y hy).2.2
  have c := abs_abs_sub_abs_le_abs_sub (x-ε*phaseCenter D y) x
  rw [sub_sub_cancel_left,abs_neg,abs_mul,abs_of_nonneg he] at c
  have d := abs_norm_sub_norm_le ξ (x • D.v y)
  rw [norm_smul,Real.norm_eq_abs,D.unit y (sub hy),mul_one,abs_sub_comm] at d
  change |(|x|)-‖ξ‖| ≤ ‖Flat.perp D y ξ‖ at d
  rw [amplitude_eq]
  change |(|x-ε*phaseCenter D y|)-‖ξ‖| ≤ _
  calc
    _ ≤ |(|x-ε*phaseCenter D y|)-(|x|)|+|(|x|)-‖ξ‖| := abs_sub_le .. 
    _ ≤ _ := by linarith only [c,d,mul_le_mul_of_nonneg_left β he]

/-- These two changes require no hypothesis at the output point. -/
theorem rough_displacement {mode : FiberBound} (D : Data m q) (adm : AdmissibleFor mode D.flat D.remainder)
    {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ D.flat.openSet) {A : ℝ} (hA : 0≤A) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ δ y ξ, 0<δ → δ≤μ → y∈K →
      ‖ξ‖≤A*δ → ‖Flat.perp D.flat y ξ‖≤A*δ^2 → |D.flat.s y-2|≤A*δ →
      let z := step D (δ^2) (y,ξ)
      ‖z.1-y‖≤C*δ^2 ∧ |‖z.2‖-‖ξ‖|≤C*δ^2 := by
  obtain ⟨F,c,hF,hc,flip'⟩ := Slaving.flip_mismatch_step D adm hk sub hA
  obtain ⟨J,b,hJ,hb,motion⟩ := Slaving.actual_expansion D adm hk sub hA
  refine ⟨J+F+2*A,min c b,by positivity,by positivity,?_⟩
  intro δ y ξ hd ht hy hx hw hp z
  have zn := (flip' δ y ξ hd (le_min_iff.mp ht).1 hy hx hw hp).1
  have zy := (motion δ y ξ hd (le_min_iff.mp ht).2 hy hx hw).1
  refine ⟨zy.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)),?_⟩
  have h := abs_norm_sub_norm_le z.2 (-ξ)
  rw [norm_neg,sub_neg_eq_add] at h
  have de : flip D.flat y ξ+ξ = (2:ℝ) • Flat.perp D.flat y ξ := by
    unfold flip Flat.perp; rw [two_smul]; abel
  have tri := norm_add_le (z.2-flip D.flat y ξ) (flip D.flat y ξ+ξ)
  rw [show z.2-flip D.flat y ξ+(flip D.flat y ξ+ξ)=z.2+ξ by abel,de,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)] at tri
  exact h.trans (tri.trans (by linarith only [zn,hw,mul_nonneg hJ.le (sq_nonneg δ)]))

#print axioms physical_amplitude
#print axioms amplitude_norm
#print axioms rough_displacement
end EoS.R5.Cone.Confinement

module
public import EoS.R5FlatSharpIncrement
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.ColdTangent
open Set Metric
open scoped ContDiff
variable {m q : ℕ}

private def untilted (D : Data m q) : Data m q := { D with h := fun _ => 0, smoothH := contDiff_const }

private theorem affine (D : Data m q) (y : Vec m) (ξ : Vec (q+1)) (t α : ℝ) :
    (gd D (α*t) (y,ξ)).1-y = (1-α) • ((gd (untilted D) t (y,ξ)).1-y) + α • ((gd D t (y,ξ)).1-y) := by
  apply ext_inner_left ℝ
  intro v
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,SharpStep.gd_tangent,
    SharpStep.gd_tangent,SharpStep.gd_tangent]
  simp [untilted,SharpStep.dir]
  ring

private theorem no_drive (D : Data m q) (y : Vec m) : grad (hV (untilted D)) y=0 := by
  change grad (fun _ : Vec m => (0:ℝ)) y = 0
  ext i
  simp [grad]

/-- The dissipative direction of the tilt and the critical normal excursion
have independently prescribed magnitudes. The estimate is uniform in α∈[0,1]. -/
theorem scaled_tangent (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ D.openSet) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (δ α : ℝ) (y : Vec m) (a : ℝ) (w : Vec (q+1)),
      0 ≤ δ → δ ≤ 1/C → α ∈ Icc 0 1 → y ∈ K → |a| ≤ B → ‖w‖ ≤ B →
      let ξ := δ • (a • D.v y)+δ^2 • w
      let z := (gd D (α*δ^2) (y,ξ)).1
      ‖z-y+(α*δ^2) • grad (hV D) y+((δ*a)^2/2) • grad D.s y‖ ≤ C*δ^3 := by
  obtain ⟨L,hL,pure⟩ := SharpStep.tangent_step (untilted D) hk sub B
  obtain ⟨J,hJ,tilt⟩ := SharpStep.tangent_step D hk sub B
  let C := max L J
  have hLC : L ≤ C := le_max_left ..
  have hJC : J ≤ C := le_max_right ..
  refine ⟨C,hL.trans hLC,?_⟩
  intro δ α y a w hδ ht hα hy ha hw
  let ξ := δ • (a • D.v y)+δ^2 • w
  let g := grad D.s y
  let h := grad (hV D) y
  let E₀ := (gd (untilted D) (δ^2) (y,ξ)).1-y+δ^2 • ((a^2/2) • g)
  let E₁ := (gd D (δ^2) (y,ξ)).1-y+δ^2 • (h+(a^2/2) • g)
  have ep : ‖E₀‖ ≤ L*δ^3 := by
    have H := pure δ y a w hδ (ht.trans (one_div_le_one_div_of_le (by linarith) hLC)) hy ha hw
    simp only [no_drive,zero_add] at H
    exact H
  have et : ‖E₁‖ ≤ J*δ^3 := tilt δ y a w hδ (ht.trans (one_div_le_one_div_of_le (by linarith) hJC)) hy ha hw
  have eqn : (gd D (α*δ^2) (y,ξ)).1-y+(α*δ^2) • h+((δ*a)^2/2) • g = (1-α) • E₀+α • E₁ := by
    rw [affine]
    dsimp only [E₀,E₁]
    match_scalars <;> ring
  change ‖(gd D (α*δ^2) (y,ξ)).1-y+(α*δ^2) • h+((δ*a)^2/2) • g‖ ≤ _
  rw [eqn]
  calc _ ≤ ‖(1-α) • E₀‖+‖α • E₁‖ := norm_add_le ..
       _ ≤ (1-α)*(C*δ^3)+α*(C*δ^3) := by
         simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hα.1,abs_of_nonneg (sub_nonneg.mpr hα.2)]
         exact add_le_add (mul_le_mul_of_nonneg_left (ep.trans (mul_le_mul_of_nonneg_right hLC (pow_nonneg hδ _))) (sub_nonneg.mpr hα.2))
           (mul_le_mul_of_nonneg_left (et.trans (mul_le_mul_of_nonneg_right hJC (pow_nonneg hδ _))) hα.1)
       _ = _ := by ring

/-- The scalar x is any critical coordinate whose ambient vector error is of
order ε+x². Its error can have a component along the critical axis itself. -/
theorem physical_tangent (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ D.openSet) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ε x : ℝ) (y : Vec m) (ξ : Vec (q+1)),
      0 ≤ ε → ε+x^2 ≤ (1/C)^2 → y ∈ K → ‖ξ-x • D.v y‖ ≤ B*(ε+x^2) →
      let z := (gd D ε (y,ξ)).1
      ‖z-y+ε • grad (hV D) y+(x^2/2) • grad D.s y‖ ≤ C*(Real.sqrt (ε+x^2))^3 := by
  obtain ⟨C,hC,H⟩ := scaled_tangent D hk sub (max 1 B)
  refine ⟨C,hC,?_⟩
  intro ε x y ξ he hs hy hx
  let d := Real.sqrt (ε+x^2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have sq : d^2 = ε+x^2 := Real.sq_sqrt (by positivity)
  have ht : d ≤ 1/C := Real.sqrt_le_iff.mpr ⟨by positivity,hs⟩
  by_cases zero : d=0
  · have e := sq; rw [zero,zero_pow (by decide : 2 ≠ 0)] at e
    have he0 : ε=0 := by nlinarith only [he,e,sq_nonneg x]
    have hx0 : x=0 := by nlinarith only [he,e,sq_nonneg x]
    subst ε; subst x
    have hξ : ξ=0 := norm_le_zero_iff.mp (by simpa using hx)
    have g : (gd D 0 (y,0)).1=y := by
      apply sub_eq_zero.mp
      apply ext_inner_left ℝ
      intro l
      rw [SharpStep.gd_tangent,SharpStep.tangent_zero D y (sub hy) l]; simp
    simp [hξ,g]
  have pos := lt_of_le_of_ne hd (Ne.symm zero)
  let α := ε/d^2
  let a := x/d
  let w := (d^2)⁻¹ • (ξ-x • D.v y)
  have aok : α ∈ Icc 0 1 := ⟨by dsimp [α]; positivity, (div_le_one (sq_pos_of_pos pos)).mpr (by rw [sq]; linarith [sq_nonneg x])⟩
  have ratio : |a| ≤ 1 := by
    rw [show |a|=|x|/d by simp [a,abs_div,abs_of_nonneg hd],div_le_one pos]
    nlinarith only [sq,sq_abs x,abs_nonneg x,he,hd]
  have wok : ‖w‖ ≤ B := by
    rw [show ‖w‖ = ‖ξ-x • D.v y‖/d^2 by simp [w,norm_smul,div_eq_inv_mul]]
    exact (div_le_iff₀ (sq_pos_of_pos pos)).mpr (sq ▸ hx)
  have pr : α*d^2 = ε := by dsimp [α]; field_simp
  have ax : d*a=x := by dsimp [a]; field_simp
  have wrep : d^2 • w=ξ-x • D.v y := by simp [w,smul_smul,zero]
  have rep : d • (a • D.v y)+d^2 • w = ξ := by rw [smul_smul,ax,wrep]; abel
  have est := H d α y a w hd ht aok hy (ratio.trans (le_max_left ..)) (wok.trans (le_max_right ..))
  dsimp only at est
  rwa [pr,ax,rep] at est

#print axioms scaled_tangent
#print axioms physical_tangent
end EoS.R5.Flat.ColdTangent

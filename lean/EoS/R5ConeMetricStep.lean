module
public import EoS.R5ConeStatement
public import EoS.R5FlatColdTangent

/- Target: compare the metric reference step with the Cartesian step on a
slaved cone. Progress: uniform bounds before an amplitude or chart exit.
Next: combine with the cubic cone remainders in the stable bootstrap. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Stable
open Flat (Vec Pt)
open Set
open scoped ContDiff
variable {m q : ℕ}

private theorem inverse_smooth (D : Cone.Data m q) : ContDiffOn ℝ ∞
    (fun y => (D.metric.gram y).symm.toContinuousLinearMap) D.flat.openSet := by
  intro y hy
  have inv := ContinuousLinearMap.isInvertible_equiv (f:=D.metric.gram y)
  have eqn : (fun y => (D.metric.gram y).symm.toContinuousLinearMap) =
      fun y => (D.metric.gram y).toContinuousLinearMap.inverse :=
    funext (fun z => (ContinuousLinearMap.inverse_equiv _).symm)
  rw [eqn]
  exact (inv.contDiffAt_map_inverse (𝕜:=ℝ) (n:=∞)).comp_contDiffWithinAt y (D.metric.smooth y hy)

/-- On a bounded-amplitude cone the true Cartesian base step is quadratic;
the scaled normal need not have a positive lower bound. -/
theorem cartesian_base (D : Flat.Data m q) {S : Set (Vec m)} (hs : IsCompact S)
    (sub : S ⊆ D.openSet) {A : ℝ} (hA : 0 ≤ A) (K : ℝ) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ y ξ, 0 ≤ δ → δ ≤ μ → y ∈ S →
      ‖ξ‖ ≤ A*δ → ‖Flat.perp D y ξ‖ ≤ K*Cone.scale D (δ^2) y ξ →
      ‖(Flat.gd D (δ^2) (y,ξ)).1-y‖ ≤ C*δ^2 := by
  obtain ⟨L,hL,tangent⟩ := Flat.ColdTangent.physical_tangent D hs sub K
  have sm : ContDiff ℝ ∞ (Flat.hV D) := D.smoothH.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨J,hJ⟩ := hs.bddAbove_image (((Flat.SharpStep.grad_continuousOn D.isOpen sm.contDiffOn).mono sub).norm)
  obtain ⟨N,hN⟩ := hs.bddAbove_image (((Flat.SharpStep.grad_continuousOn D.isOpen D.smoothS).mono sub).norm)
  let M := max 1 (max J N)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  let a := 1+A
  have ha : 0 < a := by dsimp [a]; linarith
  have posL : 0 < L := by linarith
  refine ⟨L*a^2+M+A^2*M,min (1/(a*L)) (1/a),by positivity,by positivity,?_⟩
  intro δ y ξ hp hsmall hy hx cone
  let x := inner ℝ (D.v y) ξ
  let weight := δ^2+x^2
  have pos : 0 ≤ weight := by dsimp [weight]; positivity
  have ax : |x| ≤ A*δ := (by simpa [x,D.unit y (sub hy)] using abs_real_inner_le_norm (D.v y) ξ
    : |x| ≤ ‖ξ‖).trans hx
  have x2 : x^2 ≤ A^2*δ^2 := by simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg x) ax 2
  have ls : weight ≤ (a*δ)^2 := by
    dsimp [weight,a]
    nlinarith only [x2,mul_nonneg hA (sq_nonneg δ)]
  have lsm : a*δ ≤ 1/L := by
    apply (le_div_iff₀ posL).mpr
    nlinarith only [(le_div_iff₀ (mul_pos ha posL)).mp (le_min_iff.mp hsmall).1]
  have dsmall : a*δ ≤ 1 := by linarith only [(le_div_iff₀ ha).mp (le_min_iff.mp hsmall).2]
  have root : Real.sqrt weight ≤ a*δ := (Real.sqrt_le_iff).mpr ⟨by positivity,ls⟩
  have root3 : (Real.sqrt weight)^3 ≤ (a*δ)^2 := by
    have r := Real.sq_sqrt pos
    nlinarith only [mul_le_mul_of_nonneg_right (root.trans dsmall) (sq_nonneg (Real.sqrt weight)),r,ls]
  let z := (Flat.gd D (δ^2) (y,ξ)).1
  let Q := z-y+(δ^2) • Flat.grad (Flat.hV D) y+(x^2/2) • Flat.grad D.s y
  have est : ‖Q‖ ≤ L*(Real.sqrt weight)^3 := tangent (δ^2) x y ξ (sq_nonneg _)
    (ls.trans (pow_le_pow_left₀ (by positivity) lsm 2)) hy cone
  have gh : ‖Flat.grad (Flat.hV D) y‖ ≤ M :=
    (hJ (mem_image_of_mem _ hy)).trans ((le_max_left ..).trans (le_max_right ..))
  have gs : ‖Flat.grad D.s y‖ ≤ M :=
    (hN (mem_image_of_mem _ hy)).trans ((le_max_right ..).trans (le_max_right ..))
  change ‖z-y‖ ≤ _
  rw [show z-y = (Q - (x^2/2) • Flat.grad D.s y) - (δ^2) • Flat.grad (Flat.hV D) y by
    dsimp [Q]; abel]
  calc
    _ ≤ (‖Q‖+‖(x^2/2) • Flat.grad D.s y‖)+‖(δ^2) • Flat.grad (Flat.hV D) y‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (L*(a*δ)^2 + (x^2/2)*M) + δ^2*M := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ x^2/2),
        abs_of_nonneg (sq_nonneg δ)]
      exact add_le_add (add_le_add (est.trans (mul_le_mul_of_nonneg_left root3 posL.le))
        (mul_le_mul_of_nonneg_left gs (by positivity))) (mul_le_mul_of_nonneg_left gh (sq_nonneg δ))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right x2 hM.le,mul_nonneg hM.le (sq_nonneg x)]

/-- Replacing the metric in the reference base step costs O(δ²) on the
reachable cone. The reference normal step equals the Cartesian one. -/
theorem metric_difference (D : Cone.Data m q) {S : Set (Vec m)} (hs : IsCompact S)
    (sub : S ⊆ D.flat.openSet) {A : ℝ} (hA : 0 ≤ A) (K : ℝ) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ y ξ, 0 ≤ δ → δ ≤ μ → y ∈ S →
      ‖ξ‖ ≤ A*δ → ‖Flat.perp D.flat y ξ‖ ≤ K*Cone.scale D.flat (δ^2) y ξ →
      let raw := Flat.gd D.flat (δ^2) (y,ξ)
      let ref := Robust.step (Cone.reference D) (δ^2) (y,ξ)
      ‖ref.1-raw.1‖ ≤ C*δ^2 ∧ ref.2 = raw.2 := by
  obtain ⟨C,μ,hC,hμ,base⟩ := cartesian_base D.flat hs sub hA K
  obtain ⟨N,hN⟩ := hs.bddAbove_image (((inverse_smooth D).continuousOn.mono sub).norm)
  let M := max 1 N
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨(1+M)*C,μ,by positivity,hμ,?_⟩
  intro δ y ξ hp he hy hx cone
  let d := Flat.grad (fun u => Flat.loss D.flat (δ^2) (u,ξ)) y
  let J := (D.metric.gram y).symm.toContinuousLinearMap
  have bd : ‖d‖ ≤ C*δ^2 := by simpa [Flat.gd,d] using base δ y ξ hp he hy hx cone
  have jbound : ‖J‖ ≤ M := (hN (mem_image_of_mem _ hy)).trans (le_max_right ..)
  refine ⟨?_,by simp [Cone.reference,Robust.step,Flat.gd]⟩
  change ‖((y-J d)+0)-(y-d)‖ ≤ _
  rw [show (y-J d+0)-(y-d)= d-J d by abel]
  calc
    _ ≤ ‖d‖+‖J d‖ := norm_sub_le _ _
    _ ≤ C*δ^2+M*(C*δ^2) := add_le_add bd
      ((J.le_opNorm _).trans (mul_le_mul jbound bd (norm_nonneg _) hM.le))
    _ = _ := by ring

#print axioms cartesian_base
#print axioms metric_difference
end EoS.R5.Cone.Stable

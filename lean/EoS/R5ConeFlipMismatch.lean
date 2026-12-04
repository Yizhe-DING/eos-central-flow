module
public import EoS.R5ConeCriticalPrefix

/- Goal: measure the actual displacement from the reflection used in the
cone parity condition. Progress: retain the stable graph error in the
incoming frame. Next: integrate the two remainder derivatives on the cone. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Slaving
open Flat (Vec Pt)
open Set
open scoped ContDiff
variable {m q : ℕ}

private theorem stable_hessian_bound (D : Flat.Data m q) {y : Vec m} (hy : y ∈ D.openSet)
    {w : Vec (q+1)} (orth : inner ℝ (D.v y) w = 0) : ‖Flat.Spectrum.hessian D y w‖ ≤ 2*‖w‖ := by
  let W : Flat.Spectrum.stableSpace D y := ⟨w,orth⟩
  let T := Flat.Spectrum.stableStep D y hy
  have b := (T.le_opNorm W).trans (mul_le_mul_of_nonneg_right (Flat.Spectrum.stable_contraction D y hy) (norm_nonneg _))
  change ‖w-Flat.Spectrum.hessian D y w‖ ≤ (1-D.gap)*‖w‖ at b
  have tri := norm_sub_le w (w-Flat.Spectrum.hessian D y w)
  rw [sub_sub_cancel] at tri
  nlinarith only [b,tri,mul_nonneg D.gap_pos.le (norm_nonneg w)]

/-- On the incoming stable space, the displacement from the critical
reflection is cubic apart from a linear multiple of the graph mismatch.
The full displacement, including the critical direction, is quadratic. -/
theorem flip_mismatch_step {mode : FiberBound} (D : Cone.Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ y ξ, 0 < δ → δ ≤ μ → y ∈ S →
      ‖ξ‖ ≤ A*δ → ‖Flat.perp D.flat y ξ‖ ≤ A*δ^2 → |D.flat.s y-2| ≤ A*δ →
      let h := (step D (δ^2) (y,ξ)).2-flip D.flat y ξ
      ‖h‖ ≤ C*δ^2 ∧ ‖Flat.perp D.flat y h‖ ≤ C*δ^3+4*‖error D (δ^2) (y,ξ)‖ := by
  obtain ⟨L,μ,hL,hμ,expansion⟩ := actual_expansion D adm hs sub hA
  obtain ⟨N,hN⟩ := hs.bddAbove_image (((cubicVector_smooth D.flat).continuousOn.mono sub).norm)
  obtain ⟨M,hM⟩ := hs.bddAbove_image (drive_gradient_smooth D.flat).continuous.norm.continuousOn
  let V := max 1 (max N M)
  have hV : 0 < V := zero_lt_one.trans_le (le_max_left ..)
  let F := (1+A^2)*V
  let C := A^2+2*A+F+2*L
  have cp : 0 < C := by dsimp [C,F]; positivity
  refine ⟨C,min 1 μ,cp,lt_min one_pos hμ,?_⟩
  intro δ y ξ hd ht hy nx wx sharp h
  let v := D.flat.v y
  let P := ContinuousLinearMap.id ℝ (Vec (q+1)) - Flat.Spectrum.topProjector D.flat y
  let x := inner ℝ v ξ
  let w := Flat.perp D.flat y ξ
  let g := graph D.flat (δ^2) x y
  let e := error D (δ^2) (y,ξ)
  let H := Flat.Spectrum.hessian D.flat y
  let f := (x^2/2) • Flat.cubicVector D.flat y + δ^2 • Flat.VectorCenter.normalGrad D.flat.h (y,0)
  let r := (step D (δ^2) (y,ξ)).2-(ξ-H ξ-f)
  have nr : ‖r‖ ≤ L*δ^3 := (expansion δ y ξ hd (le_min_iff.mp ht).2 hy nx wx).2
  have unit : ‖v‖ = 1 := D.flat.unit y (sub hy)
  have xb : |x| ≤ A*δ := (abs_real_inner_le_norm ..).trans (by simpa [unit] using nx)
  have x2 : x^2 ≤ A^2*δ^2 := by simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) xb 2
  have c1 : ‖Flat.cubicVector D.flat y‖ ≤ V :=
    (hN (mem_image_of_mem _ hy)).trans ((le_max_left ..).trans (le_max_right ..))
  have c2 : ‖Flat.VectorCenter.normalGrad D.flat.h (y,0)‖ ≤ V :=
    (hM (mem_image_of_mem _ hy)).trans ((le_max_right ..).trans (le_max_right ..))
  have nf : ‖f‖ ≤ F*δ^2 := by
    apply (norm_add_le ..).trans
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ x^2/2),abs_of_nonneg (sq_nonneg δ)]
    dsimp [F]
    nlinarith only [mul_le_mul_of_nonneg_left c1 (show 0≤x^2/2 by positivity),
      mul_le_mul_of_nonneg_left c2 (sq_nonneg δ),mul_le_mul_of_nonneg_right x2 hV.le,
      mul_nonneg (sq_nonneg x) hV.le]
  have dec : ξ = x • v+w := by simp [w,x,v,Flat.perp]
  have orth : inner ℝ v w = 0 := by simp [w,Flat.perp,v,D.flat.unit y (sub hy),inner_sub_right,real_inner_smul_right]
  have eig : H v = D.flat.s y • v := (Flat.Spectrum.hessian_eq D.flat y v).trans (D.flat.eig y (sub hy))
  have Heq : H ξ = (x*D.flat.s y) • v + H w := by calc
    _ = H (x • v+w) := congrArg H dec
    _ = _ := by rw [map_add,map_smul,eig,smul_smul]
  let a := (2-D.flat.s y)*x
  have hrep : h = (a • v-H w-f)+r := by
    change (step D (δ^2) (y,ξ)).2-(w-x • v) = _
    dsimp only [r]
    rw [Heq]
    have ar : a • v = x • v+x • v-(x*D.flat.s y) • v := by rw [←add_smul,←sub_smul]; dsimp [a]; congr 1; ring
    rw [ar]
    rw [dec]
    abel
  have nf1 : ‖a • v‖ ≤ A^2*δ^2 := by
    rw [norm_smul,Real.norm_eq_abs,unit,mul_one,show a=(2-D.flat.s y)*x from rfl,abs_mul,abs_sub_comm]
    exact (mul_le_mul sharp xb (abs_nonneg _) (mul_nonneg hA hd.le)).trans_eq (by ring)
  constructor
  · rw [hrep]
    apply (norm_add_le ..).trans
    apply (add_le_add (norm_sub_le ..) nr).trans
    apply (add_le_add (add_le_add (norm_sub_le ..) nf) le_rfl).trans
    have wh := (stable_hessian_bound D.flat (sub hy) orth).trans (mul_le_mul_of_nonneg_left wx (by norm_num : (0:ℝ) ≤ 2))
    dsimp only [C]
    nlinarith only [nf1,wh,mul_le_mul_of_nonneg_right (le_min_iff.mp ht).1 (show 0 ≤ L*δ^2 by positivity),
      mul_nonneg hL.le (sq_nonneg δ)]
  · have pe : P v = 0 := by change v-inner ℝ v v • v = 0; simp [unit]
    have pf : P f = force D.flat (δ^2) x y := by
      unfold f force coupling drive
      rw [map_add,map_smul,map_smul,smul_smul]
      change (x^2/2) • _ + _ = (x^2*(1/2)) • _ + _
      rw [div_eq_mul_inv,one_div]; rfl
    have pp : P (P f) = P f := by
      change P (f-inner ℝ v f • v) = P f
      rw [map_sub,map_smul,pe,smul_zero,sub_zero]
    have ge : H g = -P f := by rw [pf]; exact graph_equation _ _ _ _ (sub hy)
    have oe : inner ℝ v e = 0 := by
      change inner ℝ v (w-g) = 0
      rw [inner_sub_right,orth,graph_orth D.flat _ _ _ (sub hy),sub_zero]
    have projNorm (u : Vec (q+1)) : ‖P u‖ ≤ 2*‖u‖ := by
      change ‖u-inner ℝ v u • v‖ ≤ _
      apply (norm_sub_le ..).trans
      rw [norm_smul,Real.norm_eq_abs,unit,mul_one]
      linarith [show |inner ℝ v u| ≤ ‖u‖ by simpa [unit] using abs_real_inner_le_norm v u]
    have eh : H e = H w + P f := by change H (w-g) = _; rw [map_sub,ge,sub_neg_eq_add]
    change ‖P h‖ ≤ _
    have prep : P h = P r-P (H e) := by
      rw [hrep,map_add,map_sub,map_sub,map_smul,pe,smul_zero,zero_sub,eh,map_add P (H w) (P f),pp]
      abel
    rw [prep]
    apply (norm_sub_le ..).trans
    have small := (projNorm r).trans (mul_le_mul_of_nonneg_left nr (by norm_num : (0:ℝ) ≤ 2))
    have stable := (projNorm (H e)).trans (mul_le_mul_of_nonneg_left (stable_hessian_bound D.flat (sub hy) oe)
      (by norm_num : (0:ℝ) ≤ 2))
    change _ ≤ C*δ^3+4*‖e‖
    have lC : 2*L ≤ C := by dsimp [C,F]; nlinarith only [sq_nonneg A,hA,mul_nonneg (by positivity : 0 ≤ 1+A^2) hV.le]
    nlinarith only [small,stable,mul_le_mul_of_nonneg_right lC (pow_nonneg hd.le 3)]

#print axioms flip_mismatch_step
end EoS.R5.Cone.Slaving

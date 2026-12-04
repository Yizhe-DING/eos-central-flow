module
public import EoS.R5FermiIdentities
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! R5-04. The entire quadratic connection term in arbitrary stable
dimension, including stable-stable coupling. Control its size, parity and
both partial derivatives on the cone. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxSize 512
namespace EoS.R5.Fermi.Connection
variable {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- At fixed base L and Q may be vector valued, bundling every tangent
coordinate. The stable-stable term need not vanish under critical flip. -/
def mixed (L : W →L[ℝ] Z) (Q : W →L[ℝ] W →L[ℝ] Z) (x : ℝ) (w : W) :=
  x • L w + Q w w

private theorem qnorm (Q : W →L[ℝ] W →L[ℝ] Z) (u v : W) :
    ‖Q u v‖ ≤ ‖Q‖*‖u‖*‖v‖ :=
  ((Q u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (Q.le_opNorm _) (norm_nonneg _))

/-- Uniform in x,w on a truncated cone, with δ=√λ. The two derivatives are
actual Fréchet derivatives of the coordinate updates. -/
theorem mixed_bounds (L : W →L[ℝ] Z) (Q : W →L[ℝ] W →L[ℝ] Z)
    {x δ K : ℝ} {w : W} (hK : 0≤K) (hδ : 0≤δ) (h1 : δ≤1)
    (hx : |x|≤δ) (hw : ‖w‖≤K*δ^2) :
    ‖mixed L Q x w‖ ≤ (‖L‖*K + ‖Q‖*K^2)*δ^3 ∧
    ‖mixed L Q x w+mixed L Q (-x) w‖ ≤ 2*‖Q‖*K^2*δ^4 ∧
    ‖deriv (fun t => mixed L Q t w) x‖ ≤ ‖L‖*K*δ^2 ∧
    ‖fderiv ℝ (fun z => mixed L Q x z) w‖ ≤ (‖L‖+2*‖Q‖*K)*δ := by
  have lw := (L.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have qww := (qnorm Q w w).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hw (norm_nonneg Q)) hw (norm_nonneg w) (mul_nonneg (norm_nonneg Q) (mul_nonneg hK (sq_nonneg _))))
  have qww' : ‖Q w w‖ ≤ ‖Q‖*K^2*δ^4 := qww.trans_eq (by ring)
  have reduce : δ^4 ≤ δ^3 := by nlinarith [mul_le_mul_of_nonneg_right h1 (pow_nonneg hδ 3)]
  have ds : δ^2 ≤ δ := by nlinarith [mul_le_mul_of_nonneg_right h1 hδ]
  refine ⟨?_,?_,?_,?_⟩
  · have mixed_bound := norm_add_le (x • L w) (Q w w)
    rw [norm_smul,Real.norm_eq_abs] at mixed_bound
    have a := mul_le_mul hx lw (norm_nonneg _) hδ
    have b := qww'.trans (mul_le_mul_of_nonneg_left reduce (mul_nonneg (norm_nonneg Q) (sq_nonneg K)))
    unfold mixed
    nlinarith only [mixed_bound,a,b]
  · have eq : mixed L Q x w + mixed L Q (-x) w = Q w w + Q w w := by
      unfold mixed
      rw [neg_smul]
      abel
    rw [eq]
    linarith only [norm_add_le (Q w w) (Q w w),qww']
  · have d : HasDerivAt (fun t => mixed L Q t w) (L w) x := by
      simpa only [one_smul,mixed,id_eq] using (((hasDerivAt_id x).smul_const (L w)).add_const (Q w w))
    rw [d.deriv]
    exact lw.trans_eq (by ring)
  · have hL := L.hasFDerivAt (x:=w)
    have hQ := Q.hasFDerivAt.clm_apply (hasFDerivAt_id w)
    have d := ((hL.const_smul x).add hQ).fderiv
    change fderiv ℝ (fun z => mixed L Q x z) w = _ at d
    rw [d]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    change ‖x • L z + (Q w z + Q z w)‖ ≤ _
    have n := norm_add_le (x • L z) (Q w z + Q z w)
    rw [norm_smul,Real.norm_eq_abs] at n
    have w' := hw.trans (mul_le_mul_of_nonneg_left ds hK)
    have a := mul_le_mul hx (L.le_opNorm z) (norm_nonneg _) hδ
    have b := (qnorm Q w z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left w' (norm_nonneg Q)) (norm_nonneg z))
    have c := (qnorm Q z w).trans
      (mul_le_mul_of_nonneg_left w' (mul_nonneg (norm_nonneg Q) (norm_nonneg z)))
    nlinarith only [n,a,b,c,norm_add_le (Q w z) (Q z w)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two coefficient operators of the genuine F5 quadratic term. -/
def cross (A H : E →L[ℝ] E) (s : ℝ) (v : E) : E →L[ℝ] ℝ :=
  (innerSL ℝ (A v)).comp (H - s • ContinuousLinearMap.id ℝ E)

def stable (A H : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp A H

theorem geometric_mixed (A H : E →L[ℝ] E) (s x : ℝ) (v w : E)
    (eig : H v = s • v) (skew : ∀ a b, inner ℝ (A a) b = -inner ℝ a (A b)) :
    inner ℝ (A (x • v+w)) (H (x • v+w)) = mixed (cross A H s v) (stable A H) x w :=
  connection_quadratic A H s x v w eig skew

/-- Differentiating smooth coefficient fields in a fixed moving eigenframe has
the same cone weight as their values. Assumed derivatives are only those of
the original coefficient fields, with the fiber coordinates held fixed. -/
theorem base_derivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : Y → W →L[ℝ] Z} {Q : Y → W →L[ℝ] W →L[ℝ] Z} {y : Y}
    {L' : Y →L[ℝ] W →L[ℝ] Z} {Q' : Y →L[ℝ] W →L[ℝ] W →L[ℝ] Z}
    (hL : HasFDerivAt L L' y) (hQ : HasFDerivAt Q Q' y)
    {B₁ B₂ : ℝ} (h₁ : 0≤B₁) (h₂ : 0≤B₂)
    (boundL : ∀ z, ‖L' z‖ ≤ B₁*‖z‖) (boundQ : ∀ z, ‖Q' z‖ ≤ B₂*‖z‖)
    {x δ K : ℝ} {w : W} (hK : 0≤K) (hδ : 0≤δ) (h1 : δ≤1)
    (hx : |x|≤δ) (hw : ‖w‖≤K*δ^2) :
    ‖fderiv ℝ (fun t => mixed (L t) (Q t) x w) y‖ ≤
      (B₁*K+B₂*K^2)*δ^3 := by
  have lc := hL.clm_apply (hasFDerivAt_const w y)
  have qc := (hQ.clm_apply (hasFDerivAt_const w y)).clm_apply (hasFDerivAt_const w y)
  have d := ((lc.const_smul x).add qc).fderiv
  change fderiv ℝ (fun t => mixed (L t) (Q t) x w) y = _ at d
  rw [d]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have h := (mixed_bounds (L' z) (Q' z) hK hδ h1 hx hw).1
  have b := mul_le_mul_of_nonneg_right (boundL z) hK
  have c := mul_le_mul_of_nonneg_right (boundQ z) (sq_nonneg K)
  have h' := mul_le_mul_of_nonneg_right (add_le_add b c) (pow_nonneg hδ 3)
  simp only [ContinuousLinearMap.comp_zero,zero_add,add_apply,smul_apply,ContinuousLinearMap.flip_apply] at *
  apply h.trans
  nlinarith only [h']

#print axioms mixed_bounds
#print axioms geometric_mixed
#print axioms base_derivative
end EoS.R5.Fermi.Connection

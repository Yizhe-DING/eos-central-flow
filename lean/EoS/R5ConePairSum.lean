module
public import EoS.R5ConeEntryLayer

/-! Goal: sum a variable-gain action recurrence on both parities with its
actual geometric entrance layer. Progress: scalar finite-prefix estimate.
Next: attach the physical reference gain to each genuine pair. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Confinement
open Finset

private theorem memory_sum {γ : ℝ} (hg : 0<γ) (h1 : γ≤1) (k : ℕ) :
    (∑ j ∈ range k, (1-γ)^j) ≤ 1/γ := by
  have eqn : (∑ j ∈ range k, (1-γ)^j)*γ = 1-(1-γ)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,add_mul,ih,pow_succ]; ring
  exact (le_div_iff₀ hg).mpr (by linarith [pow_nonneg (sub_nonneg.mpr h1) k])

/-- The multiplier g carries the accumulated, possibly variable drift.
The entrance contribution is summed only over the finite prefix and is
bounded uniformly, also when the spectral gap is one. -/
theorem pair_accumulation (g z : ℕ → ℝ) (v : ℝ) {k : ℕ} {δ γ T G C B : ℝ}
    (hd : 0<δ) (d1 : δ≤1) (hg : 0<γ) (h1 : γ≤1) (hG : 1≤G) (hC : 0≤C)
    (time : (k:ℝ)*δ^2≤T)
    (gain : ∀ j≤k, 1/G≤g j ∧ g j≤G)
    (start : ∀ j≤k, j≤1 → |z j/g j-v| ≤ B*δ)
    (pairs : ∀ j, j+2≤k →
      |z (j+2) - (g (j+2)/g j)*z j| ≤ C*(δ^3+δ^2*(1-γ)^j)) :
    |z k - g k*v| ≤ G*(B+G*C*(T+1/γ))*δ := by
  let w (j : ℕ) := δ^3+δ^2*(1-γ)^j
  have w0 (j : ℕ) : 0≤w j := by dsimp [w]; have := sub_nonneg.mpr h1; positivity
  have Gp : 0<G := by linarith
  have gc : 0≤G*C := mul_nonneg Gp.le hC
  have pos (j : ℕ) (hj : j≤k) : 0<g j := (one_div_pos.mpr Gp).trans_le (gain j hj).1
  have pair (j : ℕ) (hj : j+2≤k) :
      |z (j+2)/g (j+2)-z j/g j| ≤ G*C*w j := by
    have zj := (pos j (by omega)).ne'
    have zn := (pos (j+2) hj).ne'
    have id : z (j+2)/g (j+2)-z j/g j =
        (z (j+2) - (g (j+2)/g j)*z j)/g (j+2) := by field_simp
    rw [id,abs_div,abs_of_pos (pos _ hj)]
    have low := (div_le_iff₀ Gp).mp (gain (j+2) hj).1
    apply (div_le_iff₀ (pos _ hj)).mpr
    exact (pairs j hj).trans (by nlinarith only [mul_le_mul_of_nonneg_right low (mul_nonneg hC (w0 j))])
  have all (n : ℕ) (hn : n≤k) : |z n/g n-v| ≤ B*δ+G*C*(∑ i ∈ range n, w i) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases small : n≤1
      · exact (start n hn small).trans (le_add_of_nonneg_right
          (mul_nonneg gc (sum_nonneg (fun i _ => w0 i))))
      · obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
        have old := ih j (by omega) (by omega)
        have tri := abs_sub_le (z (j+2)/g (j+2)) (z j/g j) v
        rw [sum_range_succ,sum_range_succ]
        nlinarith only [tri,pair j hn,old,mul_nonneg gc (w0 (j+1))]
  have sum : (∑ i ∈ range k, w i) ≤ (T+1/γ)*δ := by
    simp only [w,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←Finset.mul_sum]
    have d2 : δ^2≤δ := by nlinarith only [mul_le_mul_of_nonneg_left d1 hd.le]
    nlinarith only [mul_le_mul_of_nonneg_right time hd.le,
      mul_le_mul_of_nonneg_left (memory_sum hg h1 k) (sq_nonneg δ),
      mul_le_mul_of_nonneg_right d2 (one_div_nonneg.mpr hg.le)]
  have za := (all k le_rfl).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left sum gc))
  have eq : z k-g k*v=g k*(z k/g k-v) := by field_simp [(pos k le_rfl).ne']
  rw [eq,abs_mul,abs_of_pos (pos k le_rfl)]
  have b := mul_le_mul (gain k le_rfl).2 za (abs_nonneg _) Gp.le
  exact b.trans_eq (by ring)

#print axioms pair_accumulation
end EoS.R5.Cone.Confinement

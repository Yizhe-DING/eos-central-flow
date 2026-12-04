module

public import EoS.R4GaussianStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss

/-- Fixed slow horizon for the stopped square-error recursion. -/
theorem gauss_rate (T H K : ℝ) (hT : 0≤T) (hH : 1≤H) (hK : 0≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ δ τ : ℝ, 0<δ → δ≤1 → ∀ k : ℕ, (k:ℝ)*δ^2≤T →
      (1+H*δ^2)^k*(K*δ^2+(k:ℝ)*(H*(δ^3+τ^2)))≤C*(δ+(τ/δ)^2) := by
  let B := K+T*H+1
  have hn : 0≤H := zero_le_one.trans hH
  have bp : 0<B := by unfold B; positivity
  refine ⟨Real.exp (T*H)*B,mul_pos (Real.exp_pos _) bp,?_⟩
  intro δ τ hδ sm k htime
  have factor : (1+H*δ^2)^k≤Real.exp (T*H) := by
    have hu := pow_le_pow_left₀ (show 0≤1+H*δ^2 by positivity)
      (show 1+H*δ^2≤Real.exp (H*δ^2) by linarith only [Real.add_one_le_exp (H*δ^2)]) k
    rw [←Real.exp_natCast_mul] at hu
    exact hu.trans (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right htime hn]))
  let r := δ+(τ/δ)^2
  have rp : 0≤r := by unfold r; positivity
  have no : (τ/δ)^2*δ^2=τ^2 := by field_simp
  have bound : K*δ^2+(k:ℝ)*(H*(δ^3+τ^2))≤B*r := by
    have k1 : K*δ^2≤K*δ := by nlinarith only [mul_le_mul_of_nonneg_left sm (mul_nonneg hK hδ.le)]
    have t1 := mul_le_mul_of_nonneg_right htime (mul_nonneg hn rp)
    have ident : (k:ℝ)*δ^2*(H*r)=(k:ℝ)*(H*(δ^3+τ^2)) := by
      dsimp [r]; rw [←no]; ring
    rw [ident] at t1
    dsimp [B,r] at *
    nlinarith only [k1,t1,mul_nonneg hK (sq_nonneg (τ/δ)),sq_nonneg (τ/δ),hδ]
  have nn : 0≤K*δ^2+(k:ℝ)*(H*(δ^3+τ^2)) := by positivity
  exact (mul_le_mul factor bound nn (Real.exp_pos _).le).trans_eq (by ring)

end EoS.R4.Gauss

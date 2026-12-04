module

public import EoS.R4ExitEnergy

@[expose] public section
noncomputable section
namespace EoS.R4.Exit

/-- Uniform two-sided tail budget, including exponentially depleted q. -/
theorem sharp_tail (η : ℝ) (hη : 0<η) : ∃ N : ℝ, 1≤N ∧ ∀ ε q V : ℝ,
    0<ε → 0<q → N*ε≤V → ε*q + ε^2 + |q*pot ε q-q^2| ≤ η*(q^2+ε*V) := by
  let t := η/2
  let A := 1+2*|Real.log t|
  let C := 5+A^2/(2*η)
  let N := max 1 (C/η)
  have ht : 0<t := by dsimp [t]; positivity
  refine ⟨N,le_max_left _ _,?_⟩
  intro ε q V he hq hV
  let z := q/(2*ε)
  have hz : 0<z := by dsimp [z]; positivity
  have scaled : 2*ε*z=q := by dsimp [z]; field_simp
  have hi := Real.log_le_sub_one_of_pos (mul_pos ht hz)
  rw [Real.log_mul ht.ne' hz.ne'] at hi
  have lo := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at lo
  have inv := mul_le_mul_of_nonneg_left lo hz.le
  rw [mul_sub,mul_inv_cancel₀ hz.ne',mul_one] at inv
  have lo' : -(z*(1+Real.log z)) ≤ 1 := by linarith only [inv,hz.le]
  have hi' : z*(1+Real.log z) ≤ t*z^2+|Real.log t| *z := by
    nlinarith only [mul_le_mul_of_nonneg_left hi hz.le,
      mul_le_mul_of_nonneg_right (neg_abs_le (Real.log t)) hz.le]
  have sc : q*pot ε q-q^2= -(4*ε^2)*(z*(1+Real.log z)) := by
    unfold pot; change q*(q-2*ε-2*ε*Real.log z)-q^2=_
    rw [←scaled]; ring
  have sc2 : 4*ε^2*(t*z^2+|Real.log t| *z)=t*q^2+2*|Real.log t| *ε*q := by
    rw [←scaled]; ring
  have cost : |q*pot ε q-q^2| ≤ t*q^2+2*|Real.log t| *ε*q+4*ε^2 := by
    rw [sc]; apply abs_le.mpr
    constructor
    · have h := mul_le_mul_of_nonneg_left hi' (show 0≤4*ε^2 by positivity)
      rw [sc2] at h; linarith only [h,sq_nonneg ε]
    · have h := mul_le_mul_of_nonneg_left lo' (show 0≤4*ε^2 by positivity)
      linarith only [h,show 0≤t*q^2+2*|Real.log t| *ε*q by positivity]
  have young : A*ε*q ≤ η/2*q^2+(A^2/(2*η))*ε^2 := by
    apply (mul_le_mul_iff_right₀ (show 0<2*η by positivity)).mp
    field_simp
    nlinarith only [sq_nonneg (η*q-A*ε)]
  have pay : C*ε^2 ≤ η*(ε*V) := by
    have H := (div_le_iff₀ hη).mp (show C/η≤N from le_max_right _ _)
    have h := mul_le_mul_of_nonneg_left H (sq_nonneg ε)
    have h' := mul_le_mul_of_nonneg_left hV (mul_pos hη he).le
    nlinarith only [h,h']
  dsimp only [t,A,C] at cost young pay
  linarith only [cost,young,pay]

end EoS.R4.Exit

module

public import EoS.R4ExitSharpSize
public import EoS.R4ExitSharpTail

@[expose] public section
noncomputable section
namespace EoS.R4.Exit

/-- Uniform discrete normal form in the intermediate energy range.
Both thresholds are independent of the particular orbit. -/
theorem local_error (j η : ℝ) (hη : 0<η) :
    ∃ K R : ℝ, 1≤K ∧ 0<R ∧ ∀ ε q y Q Y : ℝ, 0<ε → 0<q → |y|≤1/4 → |Y|≤1/4 →
      Q=q*(1+y+y^2)^2 → Y=y+(1+2*y)*(ε-q/2) → K*ε≤en ε q y → en ε q y≤R →
      |adjusted j ε Q Y-adjusted j ε q y-(4/3)*ε*en ε q y+j*(q^2+2*q*y^2-12*ε*y^2)|≤
        η*(q^2+q*y^2+ε*en ε q y) := by
  obtain ⟨d,M,hd,hM,jet⟩ := sharp_coefficients j (η/2) (by positivity)
  obtain ⟨N,hN,tail⟩ := sharp_tail (η/(2*M)) (by positivity)
  obtain ⟨R,hR,sz⟩ := small_coords d hd
  refine ⟨N,R,hN,hR,?_⟩
  intro ε q y Q Y he hq hy hY hQ hn lo hi
  let V := en ε q y
  have eb : ε≤V := by linarith only [mul_le_mul_of_nonneg_right hN he.le,lo]
  have est := jet ε q y Q Y he hq hy hY hQ hn (sz ε q y he hq hy eb hi)
  have cut := mul_le_mul_of_nonneg_left (tail ε q V he hq lo) hM.le
  have scale : M*(η/(2*M)*(q^2+ε*V))=η/2*(q^2+ε*V) := by field_simp
  rw [scale] at cut
  change _≤η*(q^2+q*y^2+ε*V)
  change _≤η/2*(q^2+q*y^2+ε*V)+_ at est
  linarith only [est,cut,mul_nonneg hη.le (mul_nonneg hq.le (sq_nonneg y))]

end EoS.R4.Exit

module

public import EoS.R4GaussianWitnessStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss

theorem sliding_witness_of_law (law' : SlidingNoiseLaw) : GaussianSlidingWitness := by
  intro η hη
  obtain ⟨C,μ,c,m,est⟩ := law' 1 0 η zero_le_one le_rfl hη
  refine ⟨2*C,min μ 1,by positivity,lt_min m zero_lt_one,?_⟩
  intro ε he he'
  have e1 := he'.trans (min_le_right _ _)
  have noise : ε^2≤ε := by nlinarith only [mul_le_mul_of_nonneg_left e1 he.le]
  have time : (⌊1/ε⌋₊:ℝ)*ε≤1 := (le_div_iff₀ he).mp (Nat.floor_le (by positivity))
  have start : |Real.sqrt ε|=Real.sqrt ε*Real.exp (-(0:ℝ)) := by simp
  have H := est ε (ε^2) 0 (Real.sqrt ε) he (he'.trans (min_le_left _ _)) (sq_nonneg _) noise
    le_rfl le_rfl start _ time
  have cut : ε^2/ε=ε := by field_simp
  have sr : ε≤Real.sqrt ε := Real.le_sqrt_of_sq_le noise
  apply H.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [cut]
  linarith only [mul_le_mul_of_nonneg_left (noise.trans sr) c.le]

end EoS.R4.Gauss

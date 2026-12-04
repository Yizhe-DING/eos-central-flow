module

public import EoS.R4ExitSharpError
public import EoS.R4ExitSharpLocal

@[expose] public section
noncomputable section
namespace EoS.R4.Exit

theorem sharp_lifetime : SharpLifetimeStatement :=
  sharp_from_band (band_of_estimates local_error adjusted_close)

example : type_of% sharp_lifetime = SharpLifetimeStatement := rfl

/-- Each neighborhood of zero contains a concrete step with a true first exit
whose normalized lifetime is within one hundredth of three quarters. -/
theorem sharp_witness (s : ℝ) (hs : 0<s) : ∃ ε : ℝ, 0<ε ∧ ε<s ∧
    ∃ k : ℕ, FirstExit ε k ∧ |(k:ℝ)*ε/Real.log (1/ε)-3/4|≤1/100 := by
  obtain ⟨μ,hμ,h⟩ := sharp_lifetime (1/100) (by norm_num)
  let ε := min μ (s/2)
  have he : 0<ε := lt_min hμ (by positivity)
  exact ⟨ε,he,(min_le_right μ (s/2)).trans_lt (by linarith),h ε he (min_le_left ..)⟩

#print axioms sharp_lifetime
#print axioms sharp_witness
end EoS.R4.Exit

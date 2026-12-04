module

public import EoS.TwoModeGlobalFinite
public import EoS.TwoModeGlobalGlue

@[expose] public section
noncomputable section
namespace EoS.TwoMode

/-- Every initial state has a solution on all real times, in the coordinates
used to state the invariant and the covariance estimates. -/
theorem global_existence : GlobalExistenceStatement := by
  intro a₀ b₀ u₀ v₀ w₀
  let p : Global.State := ![a₀,b₀,u₀,v₀,w₀]
  obtain ⟨γ,h0,hd⟩ := glue_intervals Global.field Global.smooth_field p (Global.finite p)
  refine ⟨fun t => γ t 0, fun t => γ t 1, fun t => γ t 2, fun t => γ t 3, fun t => γ t 4, ?_, ?_⟩
  · intro t
    have d := hasDerivAt_pi.mp (hd t)
    exact ⟨d 0,d 1,d 2,d 3,d 4⟩
  · simp [h0,p]

end EoS.TwoMode

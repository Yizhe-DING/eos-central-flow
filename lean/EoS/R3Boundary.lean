module

public import EoS.R3Tracking
public import EoS.R3TrackingLocal

@[expose] public section
noncomputable section
namespace EoS.R3

theorem boundary_tracking : TrackingStatement := tracking_of_local local_estimate

theorem sliding_tracking (T : ℝ) (hT : 0 ≤ T) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x : ℝ, 0 < ε → 0 ≤ E →
    |x| = Real.sqrt ε * Real.exp (-E) → ε*(1+E) ≤ μ →
    ∀ k : ℕ, (k:ℝ)*ε ≤ T →
    |(Sliding.orbit ε x k).r| + |(Sliding.orbit ε x k).z-(k:ℝ)*ε| ≤
      trackingConstant T * Real.sqrt (ε*(1+E)) := by
  simpa only [sliding_orbit] using boundary_tracking _ good_one T hT

theorem compact_budget : ∀ A, Good A → ∀ T : ℝ, 0 ≤ T →
    ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x₀ : ℝ, 0 < ε → 0 ≤ E →
    |x₀| = Real.sqrt ε * Real.exp (-E) → ε*(1+E) ≤ μ →
    ∀ k : ℕ, (k:ℝ)*ε ≤ T →
    let p := orbit A ε x₀ k
    p.x ≠ 0 ∧ ε+p.x^2+p.r^2 ≤ 1024*(T+4)^2*(ε*(1+E)) ∧
    power A ε p ≤ 2*(ε*(1+E)) ∧ |p.z-(k:ℝ)*ε| ≤ 1/4 := by
  intro A hA T hT
  obtain ⟨μ,hμ,est⟩ := tracking_map_budget next local_estimate transport A hA T hT
  refine ⟨μ,hμ,fun ε E x he hE hx hs k hk => ?_⟩
  simpa only [map_eq_orbit hA] using (est ε E x he hE hx hs k hk).2

end EoS.R3

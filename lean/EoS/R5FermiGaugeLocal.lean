module
public import EoS.R5FermiReduction

/- Strengthen the conclusion to a perturbation required to agree with the
physical tangent update only on an arbitrarily short interval of seed sizes. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiGauge.Model

private theorem agrees_near_zero {ρ : ℝ → Flat.Pt 2 1 → Flat.Pt 2 1}
    (h : Robust.Admissible data ρ) (r₀ : ℝ) (hr₀ : 0<r₀) :
    Robust.Admissible data (fun ε p => if ε < r₀^2 then ρ ε p else remainder ε p) := by
  intro y hy
  obtain ⟨V,hV,mem,sub,r,C,hr,hC,A,smooth,bound⟩ := h y hy
  let s := min r (r₀^2/2)
  have hs : 0<s := lt_min hr (by positivity)
  have sr : s ≤ r := min_le_left ..
  have sb : s < r₀^2 := (min_le_right ..).trans_lt (by nlinarith [sq_pos_of_pos hr₀])
  refine ⟨V,hV,mem,sub,s,C,hs,hC,A,smooth.mono ?_,?_⟩
  · intro p hp
    exact ⟨⟨hp.1.1,Metric.ball_subset_ball sr hp.1.2⟩,
      (neg_le_neg sr).trans_lt hp.2.1,hp.2.2.trans_le sr⟩
  · intro u hu ξ hξ ε he hε
    simp only [ite_eq_left (hε.trans_lt sb)]
    exact bound u hu ξ (hξ.trans sr) ε he (hε.trans sr)

/-- Uniform matching fails even when tested only on 0<t<r₀, for every r₀>0. -/
theorem no_local_entrance_extension (r₀ : ℝ) (hr₀ : 0<r₀) :
    ¬ ∃ ρ : ℝ → Flat.Pt 2 1 → Flat.Pt 2 1, Robust.Admissible data ρ ∧
      ∀ t : ℝ, 0<t → t<r₀ → ∀ w : ℝ, w=t^2 ∨ w= -t^2 →
        (ρ (t^2) (seed t w)).1 1 = (remainder (t^2) (seed t w)).1 1 := by
  rintro ⟨ρ,h,matchY⟩
  apply reduction_obstruction.2.2.2
  refine ⟨_,agrees_near_zero h r₀ hr₀,?_⟩
  intro t ht w hw
  by_cases small : t^2 < r₀^2
  · simp only [ite_eq_left small]
    exact matchY t ht (by nlinarith [sq_nonneg (t-r₀)]) w hw
  · simp [small]

#print axioms no_local_entrance_extension
end EoS.R5.FermiGauge.Model

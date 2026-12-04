module

public import EoS.R4Cycle
public import EoS.R4Exit

@[expose] public section
noncomputable section
namespace EoS.R4

example : type_of% Cycle.even_cycle = Cycle.EvenCycleStatement := rfl
example : type_of% Exit.lifetime = Exit.LifetimeStatement := rfl
example : type_of% Exit.lifetime_lower = Exit.LowerStatement := rfl
example : type_of% Exit.lifetime_upper = Exit.UpperStatement := rfl

/-- Both signs occur at unit inward forcing. The two witnesses differ only
in the second normal derivative of the sharpness. -/
theorem signed_cycles :
    Cycle.kappa 1 1 3 0 = -1 ∧ Cycle.kappa 1 1 0 0 = 2 ∧
    ∀ D ∈ ({0,3} : Set ℝ), ∃ ε : ℝ, 0<ε ∧
      let x := Real.sqrt (2*ε)
      Cycle.gd 1 1 D 0 ε (x,0)=(-x,0) ∧ Cycle.gd 1 1 D 0 ε (-x,0)=(x,0) := by
  refine ⟨by norm_num [Cycle.kappa],by norm_num [Cycle.kappa],?_⟩
  intro D _
  obtain ⟨μ,hm,h⟩ := Cycle.even_cycle 1 1 D 0 (by norm_num) (by norm_num)
  obtain ⟨_,p,m,_⟩ := h μ hm le_rfl
  exact ⟨μ,hm,by simpa [mul_comm] using And.intro p m⟩

theorem lifetime_witness : ∃ ε : ℝ, 0<ε ∧ ∃ k : ℕ, Exit.FirstExit ε k ∧ 0 < (k:ℝ)*ε := by
  obtain ⟨a,_,μ,ha,_,hm,h⟩ := Exit.lifetime
  let ε := min μ (1/4)
  have he : 0<ε := lt_min hm (by norm_num)
  obtain ⟨k,hk,hl,_⟩ := h ε he (min_le_left _ _)
  have logpos : 0<Real.log (1/ε) := Real.log_pos ((lt_div_iff₀ he).mpr (by
    have := min_le_right μ (1/4 : ℝ); change ε≤1/4 at this; linarith))
  exact ⟨ε,he,k,hk,(mul_pos ha logpos).trans_le hl⟩

#print axioms Cycle.even_cycle
#print axioms Exit.lifetime
#print axioms Exit.lifetime_lower
#print axioms Exit.lifetime_upper
#print axioms signed_cycles
#print axioms lifetime_witness

end EoS.R4

module

public import EoS.R4GaussianFinal
public import EoS.R4GaussianConvergenceStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss
open Filter Topology

theorem gaussian_convergence : GaussianConvergence := by
  intro D T Y hT flow M η hM hη ε ν E x k he hn ez ratio seeds horizon
  obtain ⟨C,μ,_,hm,bound⟩ := gaussian_weak_law D T Y hT flow M η hM hη
  have realBound : Tendsto (fun n => C*(Real.sqrt (ε n)+(ν n/ε n)^2)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.continuousAt.tendsto.comp ez).add (ratio.pow 2)).const_mul C
  have upper := ENNReal.tendsto_ofReal realBound
  rw [ENNReal.ofReal_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact .of_forall fun _ => bot_le
  · filter_upwards [ez.eventually (gt_mem_nhds hm),ratio.eventually (gt_mem_nhds zero_lt_one)] with n en rn
    have small : ν n≤ε n := by linarith only [(div_lt_iff₀ (he n)).mp rn]
    exact bound _ _ _ _ (he n) en.le (hn n) small (seeds n).1 (seeds n).2.1 (seeds n).2.2 _ (horizon n)

example : type_of% gaussian_convergence = GaussianConvergence := rfl
#print axioms gaussian_convergence
end EoS.R4.Gauss

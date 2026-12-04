module

public import EoS.R4GaussianStatement
public import EoS.R4Witnesses

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss
open MeasureTheory Set

def slidingData := movingMember (fun _ => 1) (fun _ => 0) R3.good_one contDiff_const

/-- Raw sliding-model GD with the innovation added after each transverse step. -/
def slidingRaw (ε ν : ℝ) : ℕ → Point → Stream → Point
  | 0,p,_ => p
  | j+1,p,w => slidingRaw ε ν j (kick (Sliding.step ε p) (ν*w 0)) (fun i => w (i+1))

def slidingExit (ε ν E x η : ℝ) (k : ℕ) : Set Stream :=
  {w | ∃ j≤k, (fun p : Point => p.x=0 ∨ η≤|p.r|+
    max |p.z-(j:ℝ)*ε| |physical slidingData ε p-physical slidingData 1 ⟨Real.exp (-E),0,0⟩|)
      (slidingRaw ε ν j ⟨x,0,0⟩ w)}

def SlidingNoiseLaw : Prop := ∀ T M η : ℝ, 0≤T → 0≤M → 0<η →
  ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ ε ν E x : ℝ, 0<ε → ε≤μ → 0≤ν → ν≤ε →
    0≤E → E≤M → |x|=Real.sqrt ε*Real.exp (-E) → ∀ k : ℕ, (k:ℝ)*ε≤T →
    law k (slidingExit ε ν E x η k)≤ENNReal.ofReal (C*(Real.sqrt ε+(ν/ε)^2))

end EoS.R4.Gauss

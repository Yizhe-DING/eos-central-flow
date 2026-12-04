module

public import EoS.R4NoisePositionStatement
public import EoS.R4NoiseSharp

@[expose] public section
noncomputable section
namespace EoS.R4.NoisyAction
open EoS.R3.Action EoS.R4.Action Set MeasureTheory

theorem weak_position_law : WeakPositionLaw := by
  intro T M hT hM
  obtain ⟨C,μ,hc,hm,law⟩ := weak_action_law T M 1 hT hM zero_lt_one
  obtain ⟨U,hU,seed⟩ := seed_F_bound M hM
  obtain ⟨B,hB,coerce⟩ := area_coercive 1 (le_refl _) (U+1) (by linarith)
  refine ⟨B,C,μ,by linarith,hc,hm,?_⟩
  intro ε ν E a he he' hn hne hE hEM ha k hk
  let δ := Real.sqrt ε
  let τ := ν/δ
  let I₀ := oscArea (a,0)
  have dp : 0<δ := Real.sqrt_pos.mpr he
  have d2 : δ^2=ε := Real.sq_sqrt he.le
  have dt : δ*τ=ν := by dsimp [τ]; field_simp
  have seedcap : |I₀|≤U := by
    have l : Real.log a = -E := by rw [←Real.log_abs,ha,Real.log_exp]
    simpa [I₀,oscArea,frame,phaseArea,l] using seed E hE hEM
  have inc : positionExits ε ν a B k ⊆ exits δ τ I₀ 1 k (a,0) := by
    intro w hw
    obtain ⟨j,hj,h⟩ := hw
    refine ⟨j,hj,?_⟩
    let p := sampled δ τ j (a,0) w
    have eq := raw_path_coupling δ τ j (a,0) w
    simp only [mul_zero,d2,dt] at eq
    change B*δ < |(rawSampled ε ν j (δ*a,0) w).2| at h
    rw [eq,abs_mul,abs_of_pos dp] at h
    change B*δ<δ*|p.2| at h
    change p.1=0 ∨ 1≤|oscArea p-I₀|
    apply Or.inr
    by_contra! hsmall
    have cap : oscArea p≤U+1 := by linarith only [hsmall,le_abs_self (oscArea p-I₀),le_abs_self I₀,seedcap]
    have b := (coerce 1 (Real.log p.1) p.2 (by norm_num) (le_refl _) cap).2
    linarith only [h,mul_le_mul_of_nonneg_left b dp.le]
  apply (measure_mono inc).trans
  rw [risk_is_exit_probability]
  exact law ε ν E a he he' hn hne hE hEM ha k hk

example : type_of% weak_position_law=WeakPositionLaw := rfl
#print axioms weak_position_law
end EoS.R4.NoisyAction

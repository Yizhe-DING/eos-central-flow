module

public import EoS.R3ActionStatement
public import EoS.Confinement

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open Filter
open scoped Topology

private theorem scaled_potential (b d : ℝ) (hb : 0 < b) (hd : 0 < d) (v : ℝ) :
    V b d (v+center b d) = b*(W v-center b d) := by
  have scale : Real.exp (2*center b d) = 2*b/d := by
    unfold center
    rw [show 2*(Real.log (2*b/d)/2) = Real.log (2*b/d) by ring]
    exact Real.exp_log (by positivity)
  unfold V W
  rw [mul_add 2, Real.exp_add, scale]
  field_simp
  ring

private theorem support_bound (e v : ℝ) (h : radius e ≤ |v|) :
    Real.sqrt (2*(e-W v)) = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  have he := le_abs_self e
  unfold radius at h
  unfold W
  by_cases hv : 0 ≤ v
  · rw [abs_of_nonneg hv] at h
    have hex := pow_le_pow_left₀ (by linarith : 0 ≤ v+1) (Real.add_one_le_exp v) 2
    rw [two_mul v, Real.exp_add]
    nlinarith [sq_nonneg (v-1)]
  · rw [abs_of_neg (lt_of_not_ge hv)] at h
    linarith [Real.exp_pos (2*v), abs_nonneg e]

theorem scaling : ScalingStatement := by
  intro b d hb hd
  refine ⟨scaled_potential b d hb hd, support_bound, ?_⟩
  intro H
  let a := center b d
  let e := H/b+a
  let R := radius e
  have point (v : ℝ) :
      Real.sqrt (2*(H - V b d (v+a))) = Real.sqrt b * Real.sqrt (2*(e-W v)) := by
    rw [scaled_potential b d hb hd]
    have eq : 2*(H-b*(W v-center b d)) = b*(2*(e-W v)) := by
      dsimp [e,a]
      field_simp
      ring
    rw [eq, Real.sqrt_mul hb.le]
  have changevar := intervalIntegral.integral_comp_add_right
    (fun ℓ => Real.sqrt (2*(H-V b d ℓ))) (a := -R) (b := R) a
  change (∫ ℓ in (a-R)..(a+R), Real.sqrt (2*(H-V b d ℓ)))/Real.pi = _
  rw [show a-R = -R+a by ring, show a+R = R+a by ring, ← changevar]
  simp_rw [point]
  rw [intervalIntegral.integral_const_mul]
  change _ = Real.sqrt b * ((∫ v in -R..R, Real.sqrt (2*(e-W v)))/Real.pi)
  ring

theorem original_step : OriginalStepStatement := by
  intro δ ℓ p z hδ
  dsimp only
  rw [EoS.Sliding.step_eq, EoS.Confinement.step_eq]
  have hfac := EoS.Confinement.multiplier_pos (δ*p)
  have logeq : Real.log (|-(1+δ*p+(δ*p)^2)*(δ*Real.exp ℓ)|/δ) = fastL δ ℓ p := by
    rw [abs_mul, abs_neg, abs_of_pos hfac, abs_of_pos (mul_pos hδ (Real.exp_pos ℓ))]
    rw [show (1+δ*p+(δ*p)^2)*(δ*Real.exp ℓ)/δ =
        Real.exp ℓ*(1+δ*p+(δ*p)^2) by field_simp]
    rw [Real.log_mul (Real.exp_pos ℓ).ne' hfac.ne', Real.log_exp]
    rfl
  have exp2 : Real.exp (2*ℓ) = (Real.exp ℓ)^2 := by rw [two_mul,Real.exp_add]; ring
  constructor <;> apply Prod.ext
  · exact logeq
  · dsimp [fastP]
    rw [exp2]
    field_simp
    ring
  · exact logeq
  · dsimp [fastP]
    rw [exp2]
    field_simp
    ring

private theorem determinant (m b δ ℓ p : ℝ) :
    fastDet m b δ ℓ p = 1+δ^2*(2*m +
      3*δ*p*(1+δ*p)*Real.exp (2*ℓ)/(1+δ*p+(δ*p)^2)) := by
  have hfac := EoS.Confinement.multiplier_pos (δ*p)
  have dLin := (hasDerivAt_id p).const_mul δ
  have dFac := ((dLin.const_add 1).add (dLin.pow 2)).log hfac.ne'
  have dP := (hasDerivAt_id p).add_const (δ*(b-Real.exp (2*ℓ)/2))
  have expL := ((hasDerivAt_id ℓ).const_mul 2).exp
  have l_ℓ := ((hasDerivAt_id ℓ).add_const (Real.log (1+δ*p+(δ*p)^2))).deriv
  have l_p := (dFac.const_add ℓ).deriv
  have p_p := (dP.add (((hasDerivAt_id p).const_mul (δ^2)).mul_const
    (2*m-Real.exp (2*ℓ)))).deriv
  have p_ℓ := (((expL.div_const 2).const_sub b).const_mul δ).const_add p
  have p_ℓ' := (p_ℓ.add ((expL.const_sub (2*m)).const_mul (δ^2*p))).deriv
  change deriv (fun v => v + Real.log (1+δ*p+(δ*p)^2)) ℓ = _ at l_ℓ
  change deriv (fun w => ℓ + Real.log (1+δ*w+(δ*w)^2)) p = _ at l_p
  change deriv (fun w => w+δ*(b-Real.exp (2*ℓ)/2)+δ^2*w*(2*m-Real.exp (2*ℓ))) p = _ at p_p
  change deriv (fun v => p+δ*(b-Real.exp (2*v)/2)+δ^2*p*(2*m-Real.exp (2*v))) ℓ = _ at p_ℓ'
  unfold fastDet fastL fastP
  rw [l_ℓ, l_p, p_p, p_ℓ']
  dsimp
  have hn : 1+δ*p+δ^2*p^2 ≠ 0 := by simpa [mul_pow] using hfac.ne'
  field_simp [hn, mul_pow]
  ring

theorem normalized_jacobian : JacobianStatement := by
  intro m b ℓ p
  refine ⟨fun δ => determinant m b δ ℓ p, ?_⟩
  have hcont : ContinuousAt (fun δ : ℝ =>
      2*m+3*δ*p*(1+δ*p)*Real.exp (2*ℓ)/(1+δ*p+(δ*p)^2)) 0 := by
    fun_prop (disch := norm_num)
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  simp only [mul_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0),
    div_one] at hlim
  apply hlim.congr' _
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hne : δ ≠ 0 := hδ
  rw [determinant]
  field_simp
  ring

theorem scaling_example (H : ℝ) :
    area 1 1 H = J (H+center 1 1) := by
  simpa using (scaling 1 1 (by norm_num) (by norm_num)).2.2 H

theorem step_example :
    let s := EoS.Sliding.step 1 ⟨1,0,0⟩
    let c := EoS.Confinement.step 1 (1,0)
    (Real.log |s.x|,s.r) = (0,1/2) ∧ (Real.log |c.1|,c.2) = (0,1/2) := by
  norm_num [EoS.Sliding.step_eq, EoS.Confinement.step_eq]

theorem determinant_examples :
    (∀ δ, fastDet 0 1 δ 0 0 = 1) ∧ (∀ δ, fastDet 1 1 δ 0 0 = 1+2*δ^2) := by
  constructor <;> intro δ <;> rw [determinant] <;> ring

example : type_of% scaling = ScalingStatement := rfl
example : type_of% original_step = OriginalStepStatement := rfl
example : type_of% normalized_jacobian = JacobianStatement := rfl
#print axioms scaling
#print axioms original_step
#print axioms normalized_jacobian

end EoS.R3.Action

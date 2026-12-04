module

public import EoS.R3QuarticSeparationStatement
public import EoS.R3QuarticDrift
public import EoS.R3AreaCircle

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open Set MeasureTheory

theorem unit_seed_area_pos : 0 < envF 1 0 0 := by
  let Q := chartG (0-center 1 1)
  have cen : 0 < center 1 1 := by
    unfold center
    norm_num
    positivity
  have hn : Q < 0 := by
    have H := chart_mono (show 0-center 1 1 < 0 by linarith)
    rwa [specG.2.1] at H
  let f (t : ℝ) := (-Q*Real.sin t)^2*density (Q*Real.cos t)
  have cont : Continuous f := ((continuous_const.mul Real.continuous_sin).pow 2).mul
    (density_smooth.continuous.comp (continuous_const.mul Real.continuous_cos))
  have pos := intervalIntegral.intervalIntegral_pos_of_pos_on (cont.intervalIntegrable (μ:=volume) 0 Real.pi)
    (fun t ht => mul_pos (sq_pos_of_pos (mul_pos (neg_pos.mpr hn)
      (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2))) (density_pos _)) Real.pi_pos
  have big := intervalIntegral.integral_mono_interval (f:=f) (μ:=volume) (le_refl 0) Real.pi_pos.le
    (by linarith [Real.pi_pos] : Real.pi ≤ 2*Real.pi)
    (.of_forall fun x => mul_nonneg (sq_nonneg _) (density_pos _).le) (cont.intervalIntegrable _ _)
  rw [envF_eq_circle zero_lt_one]
  simpa [circleMean,rotate,Q,f] using div_pos (pos.trans_le big) (show 0 < 2*Real.pi by positivity)

theorem quartic_separation : QuarticSeparationStatement := by
  constructor
  · intro ε r z j hj
    have hf : ContDiffAt ℝ j (fun x => Sliding.loss ε x r z) 0 := by unfold Sliding.loss; fun_prop
    have hg : ContDiffAt ℝ j (fun x : ℝ => (1/64:ℝ)*x^4) 0 := by fun_prop
    unfold quarticLoss
    simp only [zero_mul,add_zero]
    rw [iteratedDeriv_fun_add hf hg,iteratedDeriv_const_mul_field (1/64) (fun x : ℝ => x^4),
      iteratedDeriv_fun_pow_zero]
    simp [ne_of_lt hj]
  · let F := envF 1 0 0
    let gain := quarticGain (1/64) 1
    have Fpos : 0<F := unit_seed_area_pos
    have gpos : 1<gain := by dsimp [gain,quarticGain]; rw [Real.one_lt_exp_iff]; norm_num
    let gap := (gain-1)*F
    have gp : 0<gap := mul_pos (sub_pos.mpr gpos) Fpos
    obtain ⟨μ₀,h₀,H₀⟩ := quartic_drift 0 (by norm_num) 1 0 (gap/4)
      (by norm_num) (by norm_num) (by positivity)
    obtain ⟨μ₁,h₁,H₁⟩ := quartic_drift (1/64) (by norm_num) 1 0 (gap/4)
      (by norm_num) (by norm_num) (by positivity)
    let μ := min μ₀ μ₁
    have mu : 0<μ := lt_min h₀ h₁
    obtain ⟨N,hN⟩ := exists_nat_gt (1/μ)
    refine ⟨gap/2,by positivity,N,?_⟩
    intro n hn
    let ε := 1/((n:ℝ)+1)
    have den : 0 < (n:ℝ)+1 := by positivity
    have ep : 0<ε := one_div_pos.mpr den
    have nb : (N:ℝ) ≤ n := by exact_mod_cast hn
    have en : ε ≤ μ := by
      apply (div_le_iff₀ den).mpr
      have g := (div_lt_iff₀ mu).mp hN
      nlinarith only [g,mul_le_mul_of_nonneg_right nb mu.le,mu.le]
    have time : ((n+1:ℕ):ℝ)*ε=1 := by push_cast; dsimp [ε]; field_simp
    have seed : |Real.sqrt ε|=Real.sqrt ε * Real.exp (-0) := by simp
    have init (ψ : ℝ) : quarticArea ε (quarticOrbit ψ ε (Real.sqrt ε) 0)=F := by
      simp [quarticArea,quarticOrbit,F,abs_of_pos (Real.sqrt_pos.mpr ep),(Real.sqrt_pos.mpr ep).ne']
    have A := H₀ ε 0 _ ep (en.trans (min_le_left _ _)) (le_refl _) (le_refl _) seed (n+1) time.le
    have B := H₁ ε 0 _ ep (en.trans (min_le_right _ _)) (le_refl _) (le_refl _) seed (n+1) time.le
    rw [time,init] at A B
    simp [quarticGain] at A
    change |_-gain*F| ≤ gap/4 at B
    dsimp only
    have low := (abs_le.mp B).1
    have up := (abs_le.mp A).2
    change quarticArea ε (quarticOrbit 0 ε (Real.sqrt ε) (n+1))+gap/2 ≤ quarticArea ε (quarticOrbit (1/64) ε (Real.sqrt ε) (n+1))
    dsimp [gap] at low up ⊢
    linarith

example : type_of% quartic_separation = QuarticSeparationStatement := rfl
#print axioms quartic_separation

end EoS.R3.Action

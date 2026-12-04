module

public import EoS.R3ExtensionActionStatement
public import EoS.R3Extension
public import EoS.R3Averaging
public import EoS.R3AreaDifferential
public import EoS.R3TaylorCorrector

@[expose] public section
noncomputable section
namespace EoS.R3.Extension
open EoS.Sliding (Point)
open EoS.R3.Action Set
open scoped ContDiff

private theorem log_error {m e : ℝ} (hm : 3/4 ≤ m) (he : |e| ≤ 1/4) :
    |Real.log (m+e)-Real.log m| ≤ 2*|e| := by
  have hm' : 0 < m := by linarith
  have hn : 1/2 ≤ m+e := by linarith [(abs_le.mp he).1]
  have hn' : 0 < m+e := by linarith
  have ratio (v w : ℝ) (hv : 0 < v) (hw : 1/2 ≤ w) :
      Real.log v-Real.log w ≤ 2*|v-w| := by
    have hw' : 0 < w := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos hv hw')
    rw [Real.log_div hv.ne' hw'.ne'] at h
    have h' : v/w ≤ 2*|v-w|+1 := (div_le_iff₀ hw').mpr
      (by nlinarith only [le_abs_self (v-w),
          mul_nonneg (abs_nonneg (v-w)) (show 0 ≤ w-1/2 by linarith)])
    linarith
  have upper := ratio (m+e) m hn' (by linarith)
  have lower := ratio m (m+e) hm' hn
  rw [add_sub_cancel_left] at upper
  rw [show m-(m+e) = -e by ring,abs_neg] at lower
  exact abs_le.mpr ⟨by linarith,upper⟩

private theorem compact_log_kick {b : ℝ → ℝ} (hs : ContDiff ℝ ∞ b) (cap : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ → ℝ) (t : ℝ) (p : Point),
    0 < t → t ≤ 1 → p.x ≠ 0 → |phaseL t p| ≤ cap →
      |phaseL t (pertStep b A (t^2) p) - phaseL t (next A (t^2) p)| ≤ C*t^3 := by
  let R := Real.exp cap
  let f (x : ℝ) := |5*b x+x*deriv b x|
  have hc : Continuous f := by
    have hc := hs.continuous
    have hd := hs.continuous_deriv (by simp)
    dsimp [f]; fun_prop
  obtain ⟨N,hN⟩ := (isCompact_Icc : IsCompact (Icc (-R) R)).bddAbove_image hc.continuousOn
  let M := max 0 N
  have hM : 0 ≤ M := le_max_left _ _
  have hR : 0 < R := Real.exp_pos _
  refine ⟨2*M*R^3,by positivity,?_⟩
  intro A t p ht ht1 hx hl
  have hxid : |p.x|=Real.exp (phaseL t p)*t := by
    rw [phaseL,Real.exp_log (div_pos (abs_pos.mpr hx) ht),div_mul_cancel₀ _ ht.ne']
  have hx' : |p.x| ≤ R*t := by
    rw [hxid]; exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (le_abs_self _ |>.trans hl)) ht.le
  have hxR := hx'.trans ((mul_le_mul_of_nonneg_left ht1 hR.le).trans_eq (mul_one _))
  have hf : f p.x ≤ M := (hN (mem_image_of_mem f (abs_le.mp hxR))).trans (le_max_right _ _)
  let e := limited b p.x
  have eb : |e| ≤ M*|p.x|^3 := by
    dsimp [e,limited]; split_ifs
    · rw [multiplierError,abs_mul,abs_pow]
      exact mul_le_mul_of_nonneg_right hf (by positivity)
    · rw [abs_zero]; positivity
  let m := 1+A p.z*p.r+(A p.z*p.r)^2
  have hm : 3/4 ≤ m := by dsimp [m]; nlinarith [sq_nonneg (A p.z*p.r+1/2)]
  have he := limited_bound b p.x
  have hn : 0 < m+e := by change |e| ≤ 1/4 at he; linarith [(abs_le.mp he).1]
  have hlog (z : ℝ) (hz : 0 < z) :
      Real.log (|-z*p.x|/t) = Real.log z + phaseL t p := by
    rw [abs_mul,abs_neg,abs_of_pos hz,show z*|p.x|/t = z*(|p.x|/t) by ring,
      Real.log_mul hz.ne' (div_pos (abs_pos.mpr hx) ht).ne']; rfl
  change |Real.log (|-(m+e)*p.x|/t) - Real.log (|-m*p.x|/t)| ≤ _
  rw [hlog _ hn,hlog _ (by linarith),add_sub_add_right_eq_sub]
  have h := log_error hm he
  have bound := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx' 3) hM
  nlinarith only [h,eb,bound]

theorem pert_phase_step {b : ℝ → ℝ} (hs : ContDiff ℝ ∞ b)
    {A : ℝ → ℝ} (hA : Good A) : PhaseStepFor (pertStep b) A := by
  intro cap hcap
  obtain ⟨B,hB2,hBK,base⟩ := phase_step A hA cap hcap
  obtain ⟨C,hC,kick⟩ := compact_log_kick hs cap
  let N := B+C
  have hBN : B ≤ N := by dsimp [N]; linarith
  have hB : 0 < B := by linarith
  refine ⟨N,hB2.trans hBN,hBK.trans hBN,?_⟩
  intro t p ht htN hn hb hl hu
  have htB := htN.trans (one_div_le_one_div_of_le hB hBN)
  have ht1 : t ≤ 1 := by
    nlinarith only [(le_div_iff₀ hB).mp htB,mul_nonneg ht.le (show 0 ≤ B-1 by linarith)]
  obtain ⟨w,j,bs,ls,us,wB,jB,vB,hw,hj,ha⟩ := base t p ht htB hn hb hl hu
  let n := pertStep b A (t^2) p
  let n₀ := next A (t^2) p
  let d := (phaseL t n-phaseL t n₀)/t^2
  have hd : |d| ≤ C*t := by
    dsimp only [d]
    rw [abs_div,abs_of_nonneg (sq_nonneg t),div_le_iff₀ (sq_pos_of_pos ht)]
    calc
      |phaseL t n-phaseL t n₀| ≤ C*t^3 := kick A t p ht ht1 hn hl
      _ = C*t*t^2 := by ring
  have heq : phaseL t n = phaseL t n₀ + t^2*d := by
    dsimp [d]; field_simp; ring
  let a := A p.z
  let u := phaseU t p
  refine ⟨w,j+d,bs,?_,us,wB.trans hBN,?_,vB.trans hBN,
    hw.trans (mul_le_mul_of_nonneg_right hBN ht.le),?_,
    ha.trans (mul_le_mul_of_nonneg_right hBN (sq_nonneg t))⟩
  · change phaseL t n = _
    rw [heq]; change phaseL t n₀ = _ at ls
    rw [ls]; ring
  · exact (abs_add_le j d).trans (by dsimp [N]; linarith only [jB,hd,mul_le_mul_of_nonneg_left ht1 hC])
  · change |j+d-a^2*u^2/2| ≤ _
    rw [show j+d-a^2*u^2/2 = (j-a^2*u^2/2)+d by ring]
    change |j-a^2*u^2/2| ≤ B*t at hj
    exact (abs_add_le _ _).trans (by dsimp [N]; nlinarith only [hj,hd])

theorem extension_adiabatic : ExtensionActionStatement := by
  intro A hA D T M η hT hM hη
  obtain ⟨μ,hμ,H⟩ := adiabatic_map (universal_of_differential differential_corrector)
    (pertStep D.b) (pert_local local_estimate D.smoothB) (pert_transport D.b)
    A hA (pert_phase_step D.smoothB hA) T M η hT hM hη
  obtain ⟨ν,hν,V⟩ := extension_transfer A hA D T hT
  refine ⟨min μ (ν/(1+M)),lt_min hμ (by positivity),?_⟩
  intro ε E x he he' hE hEM hx k hk
  have heν : ε*(1+E) ≤ ν := (mul_le_mul_of_nonneg_left (by linarith : 1+E ≤ 1+M) he.le).trans
    ((le_div_iff₀ (by linarith : 0 < 1+M)).mp (he'.trans (min_le_right _ _)))
  rw [(V ε E x he hE hx heν k hk).1,(V ε E x he hE hx heν 0 (by simpa using hT)).1]
  exact H ε E x he (he'.trans (min_le_left _ _)) hE hEM hx k hk

#print axioms extension_adiabatic
end EoS.R3.Extension

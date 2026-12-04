module

public import EoS.R4CycleDivision
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section
noncomputable section
namespace EoS.R4.Capture
open Set Filter Topology
open scoped ContDiff

abbrev Domain := ℝ × Plane

def grad {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Domain → F) (q : Domain) :=
  fderiv ℝ f q ∘L ContinuousLinearMap.inr ℝ ℝ Plane

def hess (f : Domain → ℝ) (q : Domain) := grad (grad f) q

def breg (f : Domain → ℝ) (t : ℝ) (c p : Plane) :=
  f (t,p)-f (t,c)-grad f (t,c) (p-c)

def quad (v : Plane) := v.1^2+v.2^2

theorem quad_norm (v : Plane) : ‖v‖^2≤quad v ∧ quad v≤2*‖v‖^2 := by
  simp only [Prod.norm_def,Real.norm_eq_abs]
  rcases le_total |v.1| |v.2| with h|h
  · rw [max_eq_right h]; unfold quad
    constructor <;> nlinarith only [sq_abs v.1,sq_abs v.2,sq_nonneg v.1,pow_le_pow_left₀ (abs_nonneg _) h 2]
  · rw [max_eq_left h]; unfold quad
    constructor <;> nlinarith only [sq_abs v.1,sq_abs v.2,sq_nonneg v.2,pow_le_pow_left₀ (abs_nonneg _) h 2]

theorem grad_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Domain → F}
    {q : Domain} {n : ℕ} (hf : ContDiffAt ℝ (n+1 : ℕ) f q) : ContDiffAt ℝ n (grad f) q := by
  exact (hf.fderiv_right (m:=n) (by simp)).clm_comp contDiffAt_const

theorem grad_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Domain → F}
    {t : ℝ} {p : Plane} (hf : DifferentiableAt ℝ f (t,p)) :
    HasFDerivAt (fun v => f (t,v)) (grad f (t,p)) p :=
  hf.hasFDerivAt.comp p (hasFDerivAt_prodMk_right t p)

theorem hess_slice {f : Domain → ℝ} {t : ℝ} {p : Plane} (hf : ContDiffAt ℝ 2 f (t,p)) :
    fderiv ℝ (fderiv ℝ (fun v => f (t,v))) p = hess f (t,p) := by
  have sm := grad_smooth (n:=1) hf
  have d := grad_slice (sm.differentiableAt (by norm_num))
  apply HasFDerivAt.fderiv (d.congr_of_eventuallyEq ?_)
  have nb := (continuous_const.prodMk continuous_id).continuousAt (hf.eventually (by norm_num))
  filter_upwards [nb] with w hw
  change ContDiffAt ℝ 2 f (t,w) at hw
  exact (grad_slice (hw.differentiableAt (by norm_num))).fderiv

/-- Uniform second-order control about every centre in a neighbourhood. -/
theorem estimate {f : Domain → ℝ} {c : Plane} {m : ℝ}
    (hf : ContDiffAt ℝ 2 f (0,c)) (base : ∀ v, hess f (0,c) v v=m*quad v)
    (η : ℝ) (hη : 0<η) :
    ∃ R : ℝ, 0<R ∧ ∀ t (b p : Plane), |t|<R → dist b c<R → dist p c<R →
      |breg f t b p-m*quad (p-b)/2| ≤ η*quad (p-b) := by
  have cle := (grad_smooth (n:=0) (grad_smooth (n:=1) hf)).continuousAt
  have near := (Metric.tendsto_nhds.mp cle.tendsto) η hη
  obtain ⟨R,hR,sub⟩ := Metric.mem_nhds_iff.mp (near.and (hf.eventually (by norm_num)))
  refine ⟨R,hR,?_⟩
  intro t b p ht hb hp
  let v := p-b
  let line (s : ℝ) := b+s • v
  have ln (s : ℝ) (hs : s∈uIcc 0 1) : (t,line s)∈Metric.ball ((0:ℝ),c) R := by
    apply Metric.mem_ball.mpr
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
    refine ⟨ht,?_⟩
    rw [uIcc_of_le (by norm_num)] at hs
    have convex := convex_ball c R
    have hit := convex (show b∈Metric.ball c R from hb) (show p∈Metric.ball c R from hp)
      (by linarith [hs.2] : 0≤1-s) hs.1 (by ring : 1-s+s=1)
    have ee : line s=(1-s) • b+s • p := by dsimp [line,v]; module
    rwa [ee]
  have lineD (s : ℝ) : HasDerivAt line v s := by simpa [line] using ((hasDerivAt_id s).smul_const v).const_add b
  let g (s : ℝ) := f (t,line s)
  let dg (s : ℝ) := grad f (t,line s) v
  have deriv1 (s : ℝ) (hs : ContDiffAt ℝ 2 f (t,line s)) : HasDerivAt g (dg s) s :=
    (grad_slice (hs.differentiableAt (by norm_num))).comp_hasDerivAt s (lineD s)
  have deriv2 (s : ℝ) (hs : ContDiffAt ℝ 2 f (t,line s)) :
      HasDerivAt dg (hess f (t,line s) v v) s := by
    have h := (grad_slice ((grad_smooth (n:=1) hs).differentiableAt (by norm_num))).comp_hasDerivAt s (lineD s)
    simpa [dg,hess] using h.clm_apply (hasDerivAt_const s v)
  have gs : ContDiffOn ℝ (1+1 : ℕ) g (uIcc 0 1) := by
    intro s hs
    have smooth := (sub (ln s hs)).2
    exact (smooth.comp s (contDiffAt_const.prodMk (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)))).contDiffWithinAt
  obtain ⟨s,hs,eqn⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) (by norm_num : (0:ℝ)≠1) gs
  have hsI : s∈uIcc 0 1 := Ioo_subset_Icc_self hs
  have sm := (sub (ln s hsI)).2
  have cont : ContinuousAt (fun s => (t,line s)) s := continuousAt_const.prodMk (lineD s).continuousAt
  have de : deriv g =ᶠ[𝓝 s] dg := by
    filter_upwards [cont (sm.eventually (by norm_num))] with a ha using (deriv1 a ha).deriv
  have ss : iteratedDeriv (1+1) g s = hess f (t,line s) v v := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,de.deriv_eq,(deriv2 s sm).deriv]
  rw [ss,taylorWithinEval_succ] at eqn
  have zero := deriv1 0 (sub (ln 0 left_mem_uIcc)).2
  have val := zero.hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc (by norm_num : (0:ℝ)≠1) 0 left_mem_uIcc)
  have rem : breg f t b p=hess f (t,line s) v v/2 := by
    simp only [taylor_within_zero_eval,iteratedDerivWithin_succ,iteratedDerivWithin_zero,val] at eqn
    simpa [dg,g,line,v,breg,Nat.factorial,sub_sub] using eqn
  let H := hess f (t,line s)-hess f (0,c)
  have small : ‖H‖≤η := by
    have z := (sub (ln s hsI)).1.le
    simpa only [dist_eq_norm,H,hess] using z
  have h1 := (H v).le_opNorm v
  have h2 := H.le_opNorm v
  have nb := (quad_norm v).1
  have est : |H v v|≤η*quad v := by
    rw [←Real.norm_eq_abs]
    apply h1.trans
    have hh := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
    have hk := mul_le_mul_of_nonneg_right small (sq_nonneg ‖v‖)
    nlinarith only [hh,hk,mul_le_mul_of_nonneg_left nb hη.le]
  rw [rem]
  have eq : hess f (t,line s) v v/2-m*quad (p-b)/2=H v v/2 := by
    change _ = (hess f (t,line s) v v-hess f (0,c) v v)/2
    rw [base]; change _ = (_-m*quad (p-b))/2; ring
  rw [eq,abs_div]; norm_num
  change _ ≤ η*quad v
  linarith only [est,abs_nonneg (H v v)]

end EoS.R4.Capture

module

public import EoS.R4CycleBranch
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace EoS.R4.Capture
open Filter Set Topology MeasureTheory
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def timeD (f : ℝ × E → F) (p : ℝ × E) := fderiv ℝ f p (1,0)
def divide (f : ℝ × E → F) (p : ℝ × E) : F :=
  ∫ s in (0:ℝ)..1, timeD f (s*p.1,p.2)

theorem divide_zero (f : ℝ × E → F) (p : E) : divide f (0,p)=timeD f (0,p) := by
  simp [divide]

/-- Joint parameter division preserves finite differentiability locally. -/
theorem divide_smooth {f : ℝ × E → F} {c : E} (n : ℕ)
    (hf : ContDiffAt ℝ (n+1 : ℕ) f (0,c)) :
    ContDiffAt ℝ n (divide f) (0,c) ∧
    ∀ᶠ p in 𝓝 ((0:ℝ),c), f p = f (0,p.2)+p.1 • divide f p := by
  obtain ⟨N,hN,sN⟩ := hf.contDiffOn (m:=n+1) (by simp) (by simp)
  obtain ⟨R,hR,sub⟩ := Metric.mem_nhds_iff.mp hN
  let U := Metric.ball ((0:ℝ),c) R
  have sm : ContDiffOn ℝ (n+1 : ℕ) f U := sN.mono sub
  have op : IsOpen U := Metric.isOpen_ball
  have dc : ContDiffOn ℝ n (timeD f) U := (sm.fderiv_of_isOpen op (by simp)).clm_apply contDiffOn_const
  have map (p : ℝ × E) (hp : p∈U) {s : ℝ} (hs : s∈uIcc 0 1) : (s*p.1,p.2)∈U := by
    have d := Metric.mem_ball.mp hp
    rw [Prod.dist_eq, max_lt_iff] at d
    rw [uIcc_of_le (by norm_num)] at hs
    apply Metric.mem_ball.mpr
    rw [Prod.dist_eq,max_lt_iff]
    refine ⟨?_,d.2⟩
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg hs.1]
    have dd := d.1
    rw [Real.dist_eq,sub_zero] at dd
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt dd
  have integrand : ContDiffOn ℝ n (fun v : (ℝ × E) × ℝ => timeD f (v.2*v.1.1,v.1.2))
      (U ×ˢ uIcc 0 1) :=
    dc.comp (by fun_prop) (fun v hv => map _ hv.1 hv.2)
  have tint := ContDiffOn.parametric_intervalIntegral (μ:=volume) (f:=fun (p : ℝ × E) s => timeD f (s*p.1,p.2)) op integrand
  have U0 : U ∈ 𝓝 ((0:ℝ),c) := Metric.ball_mem_nhds _ hR
  refine ⟨tint.contDiffAt U0,?_⟩
  filter_upwards [U0] with p hp
  have H (s : ℝ) (hs : s∈uIcc 0 1) :
      HasDerivAt (fun v : ℝ => f (v*p.1,p.2)) (p.1 • timeD f (s*p.1,p.2)) s := by
    have hsU := map p hp hs
    have d := (sm.contDiffAt (op.mem_nhds hsU)).differentiableAt (by simp)
    have der := d.hasFDerivAt.comp_hasDerivAt (f:=fun v : ℝ => (v*p.1,p.2)) s
      (((hasDerivAt_id s).mul_const p.1).prodMk (hasDerivAt_const s p.2))
    simpa [Function.comp_def,timeD,←map_smul] using der
  have cc : ContinuousOn (fun s : ℝ => timeD f (s*p.1,p.2)) (uIcc 0 1) :=
    dc.continuousOn.comp (by fun_prop) (fun _ => map p hp)
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt H (cc.const_smul p.1).intervalIntegrable
  rw [intervalIntegral.integral_smul] at ft
  simp only [one_mul,zero_mul,divide] at ft ⊢
  rw [ft]; abel

end EoS.R4.Capture

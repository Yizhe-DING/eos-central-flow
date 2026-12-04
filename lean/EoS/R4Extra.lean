module

public import EoS.R4Witnesses
public import EoS.R3DoubleTracking
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section
noncomputable section
namespace EoS.R4
open Set Filter Topology
theorem berthier_coefficient : BerthierCoefficientStatement := by
  intro η ζ m _; constructor <;> ring

theorem log_jacobian_correction : LogJacobianCorrectionStatement := by
  have H : deriv (fun y : ℝ => Real.log (1+y)-y) =ᶠ[𝓝 0] fun y => 1/(1+y)-1 := by
    filter_upwards [Ioi_mem_nhds (show (-1:ℝ)<0 by norm_num)] with y hy
    have h : 1+y≠0 := by have : -1<y := hy; linarith
    have d := ((((hasDerivAt_id y).const_add 1).log h).sub (hasDerivAt_id y)).deriv
    exact d
  unfold LogJacobianCorrectionStatement
  rw [H.deriv_eq]
  have h := (((hasDerivAt_const (0:ℝ) (1:ℝ)).div ((hasDerivAt_id (0:ℝ)).const_add 1) (by norm_num)).sub_const 1).deriv
  convert h using 1 <;> norm_num

def determinant (p : DoubleSeed) := p.1.1*(p.2.2.1*p.1.1+p.2.2.2*p.1.2)-
    p.1.2*(p.2.1*p.1.1+p.2.2.1*p.1.2)

theorem typical_gd : TypicalGDStatement := by
  have cd : Continuous determinant := by unfold determinant; fun_prop
  refine ⟨isOpen_ne.preimage cd,fun p => ?_,fun p hp => R3.DoubleTracking.tracking p.1 p.2 hp⟩
  let q : DoubleSeed := ((1,1),(1,0,-1))
  let curve (t : ℝ) := p+t • (q-p)
  have hc : Continuous curve := by unfold curve; fun_prop
  have c0 : curve 0=p := by simp [curve]
  have c1 : curve 1=q := by simp [curve]
  have an : AnalyticOnNhd ℝ (fun t => determinant (curve t)) univ := by
    intro x _
    let F (u v t : ℝ) := u+t*(v-u)
    change AnalyticAt ℝ (fun t =>
      F p.1.1 q.1.1 t*(F p.2.2.1 q.2.2.1 t*F p.1.1 q.1.1 t+F p.2.2.2 q.2.2.2 t*F p.1.2 q.1.2 t)-
      F p.1.2 q.1.2 t*(F p.2.1 q.2.1 t*F p.1.1 q.1.1 t+F p.2.2.1 q.2.2.1 t*F p.1.2 q.1.2 t)) x
    unfold F
    fun_prop
  by_contra hn
  rw [mem_closure_iff_frequently,not_frequently] at hn
  have tend : Tendsto curve (𝓝 0) (𝓝 p) := c0 ▸ hc.continuousAt
  have hz : (fun t => determinant (curve t)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [tend.eventually hn] with t ht
    simpa [R3.DoubleTracking.cyclic,determinant] using ht
  have eq := congrFun (an.eq_of_eventuallyEq analyticOnNhd_const hz) 1
  change determinant (curve 1)=0 at eq
  rw [c1] at eq
  norm_num [determinant,q] at eq

end EoS.R4

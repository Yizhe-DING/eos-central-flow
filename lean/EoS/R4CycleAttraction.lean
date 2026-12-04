module

public import EoS.R4CycleLyapunov

@[expose] public section
noncomputable section
namespace EoS.R4.Capture
open Set Filter Topology
open scoped ContDiff
open Branch

private theorem multiple {f : Domain → ℝ} {I : Plane → ℝ} {o : Plane} {k : ℝ}
    (sf : ContDiffAt ℝ 2 f (0,o)) (si : ContDiffAt ℝ 2 I o)
    (eq : (fun p => f (0,p))=ᶠ[𝓝 o] fun p => k*I p) :
    grad f (0,o)=k • fderiv ℝ I o ∧ hess f (0,o)=k • fderiv ℝ (fderiv ℝ I) o := by
  have df : fderiv ℝ (fun p => f (0,p)) =ᶠ[𝓝 o] fun p => k • fderiv ℝ I p := by
    filter_upwards [eq.eventually_nhds,si.eventually (by norm_num)] with p e s
    change (fun u => f (0,u))=ᶠ[𝓝 p] (fun u => k • I u) at e
    rw [e.fderiv_eq]
    exact ((s.differentiableAt (by norm_num)).hasFDerivAt.const_smul k).fderiv
  refine ⟨?_,?_⟩
  · rw [←(grad_slice (sf.differentiableAt (by norm_num))).fderiv]
    exact df.self_of_nhds
  · rw [←hess_slice sf,df.fderiv_eq]
    have d := (si.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
    exact (d.hasFDerivAt.const_smul k).fderiv

theorem positive_basin (D : Data) (hd : OneDim D) (hh : normalH D 0<0) (hk : kappa D 0<0)
    (C : ℝ → Plane) (sc : ContDiffAt ℝ ∞ C 0) (co : C 0=centre D)
    (fixc : ∀ᶠ t in 𝓝 0,two D (t,C t)=C t) :
    ∃ r : ℝ, 0<r ∧ ∀ᶠ t in 𝓝 (0:ℝ), t≠0 → ∀ p : Plane, dist p (centre D)≤r →
      Tendsto (fun n : ℕ => (fun x => two D (t,x))^[n] p) atTop (𝓝 (C t)) := by
  let o := centre D
  obtain ⟨J,G,jc,gc,gj,j0,g0⟩ := lyapunov D hd hh
  have si : ContDiffAt ℝ 2 (sliceAction D) o :=
    ((sliceAction_smooth D hh).contDiffAt (isOpen_ne_fun continuous_fst continuous_const |>.mem_nhds
      (show o.1≠0 from (root_pos D hh).ne'))).of_le (by norm_num)
  have cj : (fun p => J (0,p))=ᶠ[𝓝 o] (fun p => 1*sliceAction D p) := by simpa using j0
  have ja := multiple (jc.of_le (by norm_num)) si cj
  have ga := multiple gc si g0
  obtain ⟨di,m,hm,hi⟩ := centre_hessian D hh
  change fderiv ℝ (sliceAction D) o = 0 at di
  change ∀ v, fderiv ℝ (fderiv ℝ (sliceAction D)) o v v = m * (v.1^2+v.2^2) at hi
  have jz : grad J (0,o)=0 := by rw [ja.1,di,smul_zero]
  have gz : grad G (0,o)=0 := by rw [ga.1,di,smul_zero]
  have vs := field_smooth D o
  have ms := (two_smooth D).contDiffAt (x:=(0,o))
  obtain ⟨B,bc,bo,loss⟩ := center jc gc (vs.of_le (by norm_num)) (ms.of_le (by norm_num))
    (sc.of_le (by norm_num)) co fixc (field_eq D o) gj jz gz (field_inv D hh).surjective
  apply trap ms.continuousAt (two_zero D o) sc.continuousAt co (jc.of_le (by norm_num)) bc hm
    (show 0< -(2*kappa D 0*m) by nlinarith only [mul_neg_of_neg_of_pos hk hm]) _ _ loss
  · intro v; rw [ja.2,one_smul]; exact hi v
  · intro v; rw [bo,ga.2]
    change 2*kappa D 0*(fderiv ℝ (fderiv ℝ (sliceAction D)) o v v)=_
    rw [hi]; unfold quad; ring

theorem pair_converges {D : Data} (hd : OneDim D) {t : ℝ} {b c : Plane}
    (h : Tendsto (fun n : ℕ => (fun x => two D (t,x))^[n] b) atTop (𝓝 c)) :
    let T := planar D (t^2)
    let p := scale t c
    Tendsto (fun n : ℕ => min (dist (T^[n] (scale t b)) p) (dist (T^[n] (scale t b)) (T p))) atTop (𝓝 0) := by
  let T := planar D (t^2)
  let F (x : Plane) := two D (t,x)
  let p := scale t c
  have even (n : ℕ) : T^[2*n] (scale t b) = scale t (F^[n] b) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,Nat.add_comm,Function.iterate_add_apply,ih,Function.iterate_succ_apply',Function.iterate_one]
      rw [Function.iterate_succ_apply']
      exact two_gd D hd .. 
  have e : Tendsto (fun n : ℕ => T^[2*n] (scale t b)) atTop (𝓝 p) := by
    have sc : Continuous (scale t) := continuous_id.const_smul t
    simpa only [even,p,F,Function.comp_apply,Function.comp_def] using sc.continuousAt.tendsto.comp h
  have o : Tendsto (fun n : ℕ => T^[2*n+1] (scale t b)) atTop (𝓝 (T p)) := by
    simpa only [Function.iterate_succ_apply',Function.comp_def] using
      ((smooth_planar D (t^2)).continuous.continuousAt.tendsto.comp e)
  rw [Metric.tendsto_atTop]
  intro η ηp
  obtain ⟨K,k⟩ := Metric.tendsto_atTop.mp e η ηp
  obtain ⟨L,l⟩ := Metric.tendsto_atTop.mp o η ηp
  refine ⟨2*(K+L)+2,?_⟩
  intro n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_min dist_nonneg dist_nonneg)]
  let i := n/2
  rcases (show n=2*i ∨ n=2*i+1 by dsimp [i]; omega) with f|f
  · exact (min_le_left _ _).trans_lt (by convert k i (by omega) using 1; rw [f])
  · exact (min_le_right _ _).trans_lt (by convert l i (by omega) using 1; rw [f])

end EoS.R4.Capture

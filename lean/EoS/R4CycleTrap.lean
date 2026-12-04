module

public import EoS.R4CycleCentered

@[expose] public section
noncomputable section
namespace EoS.R4.Capture
open Set Filter Topology
open scoped ContDiff

theorem trap {M : Domain → Plane} {J B : Domain → ℝ} {C : ℝ → Plane} {o : Plane}
    (mc : ContinuousAt M (0,o)) (m0 : M (0,o)=o)
    (cc : ContinuousAt C 0) (co : C 0=o)
    (jc : ContDiffAt ℝ 2 J (0,o)) (bc : ContDiffAt ℝ 2 B (0,o))
    {m g : ℝ} (hm : 0<m) (hg : 0<g)
    (hJ : ∀ v, hess J (0,o) v v=m*quad v)
    (hB : ∀ v, hess B (0,o) v v= -g*quad v)
    (inc : ∀ᶠ z in 𝓝 ((0:ℝ),o), z.1≠0 →
       breg J z.1 (C z.1) (M z)-breg J z.1 (C z.1) z.2=z.1^2*breg B z.1 (C z.1) z.2) :
    ∃ r : ℝ, 0<r ∧ ∀ᶠ t in 𝓝 (0:ℝ), t≠0 → ∀ p : Plane, dist p o≤r →
      Tendsto (fun n : ℕ => (fun x => M (t,x))^[n] p) atTop (𝓝 (C t)) := by
  obtain ⟨R,hR,energy⟩ := estimate jc hJ (m/4) (by positivity)
  obtain ⟨S,hS,dec⟩ := estimate bc hB (g/4) (by positivity)
  have cm : Tendsto M (𝓝 ((0:ℝ),o)) (𝓝 o) := by simpa [m0] using mc.tendsto
  have both := inc.and (cm (Metric.ball_mem_nhds o hR))
  obtain ⟨d,hd,step⟩ := Metric.mem_nhds_iff.mp both
  let s := min (min R S) d
  have hs : 0<s := lt_min (lt_min hR hS) hd
  have sr : s≤R := (min_le_left _ _).trans (min_le_left _ _)
  have ss : s≤S := (min_le_left _ _).trans (min_le_right _ _)
  have sd : s≤d := min_le_right _ _
  let r := s/32
  have hr : 0<r := by dsimp [r]; positivity
  have cct : Tendsto C (𝓝 0) (𝓝 o) := by simpa [co] using cc.tendsto
  have ce := cct (Metric.ball_mem_nhds o hr)
  have ts : Tendsto (fun t : ℝ => t^2*g/(8*m)) (𝓝 0) (𝓝 0) := by
    simpa using (((continuous_id.pow 2).mul_const g).div_const (8*m)).continuousAt (x:=(0:ℝ)) |>.tendsto
  refine ⟨r,hr,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hs,ce,ts.eventually_lt_const zero_lt_one] with t ht hc ht'
  intro tn p hp
  have ht0 : |t|<s := by simpa [Metric.mem_ball,Real.dist_eq] using ht
  change dist (C t) o<r at hc
  change t^2*g/(8*m)<1 at ht'
  let W := breg J t (C t)
  let F (x : Plane) := M (t,x)
  let h := t^2*g/(8*m)
  have hp0 : 0<h := div_pos (mul_pos (sq_pos_of_ne_zero tn) hg) (by positivity)
  have hsub : 0≤1-h := by dsimp [h]; linarith
  have hrS : r=s/32 := rfl
  have hc' : dist (C t) o<s := by linarith
  have upper (x : Plane) (hx : dist x o<R) :
      m/4*‖x-C t‖^2 ≤ W x ∧ W x ≤ 2*m*‖x-C t‖^2 := by
    obtain ⟨lo,hi⟩ := abs_le.mp (energy t (C t) x (ht0.trans_le sr) (hc'.trans_le sr) hx)
    have ⟨a,b⟩ := quad_norm (x-C t)
    dsimp [W]
    constructor <;> nlinarith only [lo,hi,mul_le_mul_of_nonneg_left a hm.le,
      mul_le_mul_of_nonneg_left b hm.le,mul_nonneg hm.le (sq_nonneg ‖x-C t‖)]
  have ri : dist p o<R := by linarith
  have hpc : ‖p-C t‖≤2*r := by
    rw [←dist_eq_norm]; linarith [dist_triangle p o (C t),dist_comm o (C t)]
  have W0 := (upper p ri).2
  have bound : W p ≤ 8*m*r^2 := by
    nlinarith only [W0,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hpc 2) hm.le]
  let X (n : ℕ) := F^[n] p
  have idx (n : ℕ) : dist (X n) o<s ∧ W (X n) ≤ W p*(1-h)^n := by
    induction n with
    | zero => change dist p o<s ∧ _; exact ⟨by linarith,by simp [X]⟩
    | succ n ih =>
      let x := X n
      have inside := ih.1
      have u := upper x (inside.trans_le sr)
      have st := step (show (t,x)∈Metric.ball ((0:ℝ),o) d by
        rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
        exact ⟨ht0.trans_le sd,inside.trans_le sd⟩)
      have outside := upper (F x) (show dist (F x) o<R from st.2)
      have loss := (abs_le.mp (dec t (C t) x (ht0.trans_le ss) (hc'.trans_le ss) (inside.trans_le ss))).2
      have hd' : W (F x) ≤ W x-h*W x := by
        have ld := st.1 tn
        change W (F x)-W x=t^2*breg B t (C t) x at ld
        have gain : breg B t (C t) x ≤ -(g/4)*‖x-C t‖^2 := by
          nlinarith only [loss,mul_le_mul_of_nonneg_left (quad_norm (x-C t)).1 hg.le]
        have hu := mul_le_mul_of_nonneg_left u.2 hp0.le
        have factor : h*(2*m*‖x-C t‖^2)=t^2*(g/4)*‖x-C t‖^2 := by dsimp [h]; field_simp; ring
        rw [factor] at hu
        linarith only [ld,mul_le_mul_of_nonneg_left gain (sq_nonneg t),hu]
      have Wn : W (F x) ≤ W p*(1-h)^(n+1) := by
        have := mul_le_mul_of_nonneg_right ih.2 hsub
        change W x*(1-h)≤_ at this
        rw [pow_succ]; linarith only [hd',this]
      have start : 0≤W p := by nlinarith only [(upper p ri).1,mul_nonneg hm.le (sq_nonneg ‖p-C t‖)]
      have factor : (1-h)^(n+1)≤1 := pow_le_one₀ hsub (by linarith)
      have sqdist := mul_le_mul_of_nonneg_left factor start
      have small : ‖F x-C t‖<8*r := by
        by_contra! hlarge
        have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0≤8*r by positivity) hlarge 2) hm.le
        nlinarith only [outside.1,Wn,sqdist,bound,hv,mul_pos hm (sq_pos_of_pos hr)]
      have xx : X (n+1)=F x := Function.iterate_succ_apply' .. 
      rw [xx]
      refine ⟨?_,Wn⟩
      rw [←dist_eq_norm] at small
      linarith only [small,dist_triangle (F x) (C t) o,hc,hrS,hs]
  have z : Tendsto (fun n : ℕ => W p*(1-h)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hsub (by linarith : 1-h<1)).const_mul (W p)
  have Z (n : ℕ) : (m/4)*‖X n-C t‖^2 ≤ W p*(1-h)^n :=
    ((upper (X n) ((idx n).1.trans_le sr)).1).trans (idx n).2
  have zn := squeeze_zero (fun n => mul_nonneg (by positivity : 0≤m/4) (sq_nonneg ‖X n-C t‖)) Z z
  have nz := zn.const_mul ((m/4)⁻¹)
  have zs : Tendsto (fun n : ℕ => ‖X n-C t‖^2) atTop (𝓝 0) := by
    simpa [←mul_assoc,hm.ne',show m/4≠0 by positivity] using nz
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def,Real.sqrt_sq,abs_of_nonneg,norm_nonneg,Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp zs

end EoS.R4.Capture

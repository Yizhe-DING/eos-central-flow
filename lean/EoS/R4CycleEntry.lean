module

public import EoS.R4Centre
public import EoS.R4Drift

@[expose] public section
noncomputable section
namespace EoS.R4.Branch
open Set Filter Topology MeasureTheory
open EoS.R3.Action

private theorem universal_positive (l u : ℝ) (hne : l ≠ center 1 1 ∨ u≠0) :
    0 < envF 1 l u := by
  let Q := chartG (l-center 1 1)
  let f (t : ℝ) := (-Q*Real.sin t+u*Real.cos t)^2*density (Q*Real.cos t+u*Real.sin t)
  have cd := density_smooth.continuous
  have cf : Continuous f := by unfold f; fun_prop
  have val : ∃ t ∈ Icc 0 (2*Real.pi), 0<f t := by
    by_cases h : u=0
    · have hq : Q ≠ 0 := by
        intro e
        have h0 := chart_mono.injective (e.trans specG.2.1.symm)
        exact (hne.resolve_right (not_not.mpr h)) (sub_eq_zero.mp h0)
      refine ⟨Real.pi/2,⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩,?_⟩
      simp only [f,h,Real.sin_pi_div_two,Real.cos_pi_div_two,mul_one,mul_zero,zero_mul,add_zero,neg_sq]
      exact mul_pos (sq_pos_of_ne_zero hq) (density_pos _)
    · refine ⟨0,left_mem_Icc.mpr (by positivity),?_⟩
      simpa [f] using mul_pos (sq_pos_of_ne_zero h) (density_pos Q)
  have pos := intervalIntegral.integral_pos (f:=f) (show (0:ℝ)<2*Real.pi by positivity)
     cf.continuousOn (fun t _ => mul_nonneg (sq_nonneg _) (density_pos _).le) val
  rw [envF_eq_circle zero_lt_one]
  simpa [circleMean,rotate,Q,f] using div_pos pos (show 0<2*Real.pi by positivity)

private theorem universal_gap (g : Plane → ℝ) (cg : Continuous g) (ρ : ℝ)
    (good : g (center 1 1,0)<ρ) :
    ∃ γ : ℝ, 0<γ ∧ ∀ l u, envF 1 l u ≤ γ → g (l,u) ≤ ρ := by
  obtain ⟨K,_,coerce⟩ := area_coercive 1 (by norm_num) 1 zero_le_one
  let box : Set Plane := Icc (-K) K ×ˢ Icc (-K) K
  let bad := box ∩ {v | ρ ≤ g v}
  have cb : IsCompact bad := (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const cg)
  let A (p : Plane) := envF 1 p.1 p.2
  have ca : Continuous A := physical_differentials.1.continuousOn.comp_continuous
    (f:=fun v : Plane => ((1:ℝ),v)) (continuous_const.prodMk continuous_id) (fun _ => (show (0:ℝ)<1 by norm_num))
  have into (l u : ℝ) (h : A (l,u)≤1) : (l,u)∈box := by
    obtain ⟨a,b⟩ := coerce 1 l u (by norm_num) (le_refl _) h
    exact ⟨abs_le.mp a,abs_le.mp b⟩
  by_cases ne : bad.Nonempty
  · obtain ⟨v,hv,smallest⟩ := cb.exists_isMinOn ne ca.continuousOn
    have pos : 0<A v := by
      apply universal_positive
      by_contra! h
      have eqn : v=(center 1 1,0) := Prod.ext h.1 h.2
      have hv' := hv.2; rw [eqn] at hv'; exact (not_le_of_gt good) hv'
    refine ⟨min 1 (A v/2),lt_min zero_lt_one (by positivity),?_⟩
    intro l u h; by_contra! hn
    have H := smallest ⟨into l u (h.trans (min_le_left _ _)),hn.le⟩
    change A v ≤ A (l,u) at H
    linarith only [pos,H,h.trans (min_le_right _ _)]
  · refine ⟨1,zero_lt_one,?_⟩
    intro l u h
    by_contra! hn
    exact ne ⟨(l,u),into _ _ h,hn.le⟩

theorem small_physical (D : Data) (hn : normalH D 0<0) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ γ α : ℝ, 0<γ ∧ 0<α ∧ ∀ ε x r : ℝ, 0<ε → x≠0 → |r|≤α →
      physical D ε ⟨x,r,0⟩ ≤ γ → |(|x|/Real.sqrt ε)-root D|+|r/Real.sqrt ε|≤ρ := by
  let a := slope D 0
  let b := -a*normalH D 0
  let d := a^2
  have ha : 0<a := R4.slope_pos D 0
  have hb : 0<b := mul_pos_of_neg_of_neg (neg_neg_of_pos ha) hn
  have hd : 0<d := sq_pos_of_pos ha
  have hs := Real.sqrt_pos.mpr hb
  let g (p : Plane) := |Real.exp (p.1-center 1 1+center b d)-root D|+(2*Real.sqrt b/a)*|p.2|
  have cg : Continuous g := by unfold g; fun_prop
  have e : Real.exp (center b d)=root D := by
    unfold R3.Action.center root
    have pos : 0<2*b/d := by positivity
    have deq : 2*b/d= -2*normalH D 0/slope D 0 := by
      dsimp only [d,b,a]; field_simp
    rw [←deq]
    apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt pos.le, sq,←Real.exp_add]
    convert Real.exp_log pos using 2; ring
  have zero : g (center 1 1,0)<ρ := by simpa [g,e] using hρ
  obtain ⟨γ,hγ,gap⟩ := universal_gap g cg ρ zero
  have near : ∀ᶠ r : ℝ in 𝓝 0, a/2 < meanSlope D (r,0) := by
    have cm : Continuous (fun r : ℝ => meanSlope D (r,0)) := (mean_smooth D).continuous.comp
      (continuous_id.prodMk continuous_const)
    apply cm.continuousAt.eventually (Ioi_mem_nhds _)
    change a/2 < meanSlope D (0,0)
    rw [mean_sheet]; change a/2<a; linarith
  obtain ⟨α,hα,sub⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨Real.sqrt b*γ,α/2,mul_pos hs hγ,by positivity,?_⟩
  intro ε x r he hx hr hi
  let δ := Real.sqrt ε
  have hδ : 0<δ := Real.sqrt_pos.mpr he
  let l := Real.log (|x|/δ)
  let u := (D.s (r,0)-2)/δ
  have eqn := area_universal hb hd l u
  change area b d (u^2/2+V b d l) ≤ _ at hi
  rw [eqn] at hi
  have H := gap _ _ ((mul_le_mul_iff_right₀ hs).mp hi)
  dsimp only [g,Prod.fst,Prod.snd] at H
  rw [show l-center b d+center 1 1-center 1 1+center b d=l by ring,
    Real.exp_log (div_pos (abs_pos.mpr hx) hδ)] at H
  have m : a/2<meanSlope D (r,0) := sub (by rw [Metric.mem_ball,Real.dist_eq,sub_zero]; linarith)
  have bound : |r/δ| ≤ (2*Real.sqrt b/a)*|u/Real.sqrt b| := by
    rw [abs_div u,abs_of_pos hs]
    dsimp only [u]; rw [←mean_identity]; simp only [abs_div,abs_mul,abs_of_pos hδ,abs_of_pos (by linarith : 0<meanSlope D (r,0))]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left m.le (abs_nonneg r)]
  linarith only [H,bound]

end EoS.R4.Branch

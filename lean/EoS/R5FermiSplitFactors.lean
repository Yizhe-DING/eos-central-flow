module
public import EoS.R5FermiLocalBounds

/-! Goal: obtain the frozen split cone class from local signed factors.
Progress: compact uniformization and rescaling. Next: apply to the Fermi step. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Fermi.Weighted
open Flat (Vec Pt)
open Filter Set
open scoped ContDiff Topology
variable {m q : ℕ}

private theorem uniform_compact {P : Type*} [TopologicalSpace P] {H : Set P}
    {B : ℝ → ℝ × P → Prop} (compact : IsCompact H)
    (mono : ∀ {C J p}, C ≤ J → B C p → B J p)
    (near : ∀ a∈H, ∃ C : ℝ, 0<C ∧ ∀ᶠ p in 𝓝 ((0:ℝ),a), B C p) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ a∈H, B C (t,a) := by
  apply compact.induction_on (p:=fun S => ∃ C : ℝ, 0<C ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ a∈S, B C (t,a))
  · exact ⟨1,zero_lt_one,by simp⟩
  · intro S U sub ⟨C,hC,b⟩
    exact ⟨C,hC,b.mono fun _ h _ ha => h _ (sub ha)⟩
  · intro S U ⟨C,hC,b⟩ ⟨J,_,d⟩
    refine ⟨max C J,lt_of_lt_of_le hC (le_max_left ..),?_⟩
    filter_upwards [b,d] with t ht hu a ha
    exact ha.elim (fun h => mono (le_max_left ..) (ht a h)) (fun h => mono (le_max_right ..) (hu a h))
  · intro a ha
    obtain ⟨C,hC,b⟩ := near a ha
    rw [nhds_prod_eq] at b
    obtain ⟨U,hU,V,hV,inc⟩ := mem_prod_iff.mp b
    exact ⟨V,mem_nhdsWithin_of_mem_nhds hV,C,hC,Filter.Eventually.mono hU fun t ht b hb => inc (a:=(t,b)) ⟨ht,hb⟩⟩

/-- Smooth factors are required separately as germs at each zero-radius
parameter. Compactness supplies a single radius and a single constant over
all normalized cone coordinates, including the zero section. -/
theorem split_of_factors (D : Flat.Data m q) (v : Vec (q+1))
    (axis : ∀ y ∈ D.openSet, D.v y = v) (R : State m q → Pt m q)
    (smooth : ∀ y ∈ D.openSet, ContDiffAt ℝ ∞ R ((y,0),0))
    (factors : ∀ a : Param m q, a.1 ∈ D.openSet → LocalFactors v R a) :
    Cone.SplitAdmissible D (fun ε p => R (p,ε)) := by
  intro K hK y₀ hy₀
  obtain ⟨η,hη,inside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (D.isOpen.mem_nhds hy₀)
  let V := Metric.ball y₀ (min 1 η)
  have hyV : y₀∈V := Metric.mem_ball_self (lt_min zero_lt_one hη)
  have V1 : V ⊆ Metric.closedBall y₀ 1 :=
    (Metric.ball_subset_ball (min_le_left ..)).trans Metric.ball_subset_closedBall
  have Vη : V ⊆ Metric.closedBall y₀ η :=
    (Metric.ball_subset_ball (min_le_right ..)).trans Metric.ball_subset_closedBall
  let H := box (q:=q) y₀ K ∩ (Prod.fst ⁻¹' Metric.closedBall y₀ η)
  have compact : IsCompact H := (box_compact y₀ K).inter_right
    (Metric.isClosed_closedBall.preimage continuous_fst)
  obtain ⟨C,hC,uniform⟩ := uniform_compact (B:=RayBounds v R) compact
    (fun h b => b.mono h) (fun a ha => local_ray_bounds (smooth a.1 (inside ha.2)) (factors a (inside ha.2)))
  obtain ⟨s,hs,rad⟩ := Metric.mem_nhds_iff.mp uniform
  let r := min (1/2 : ℝ) (s^2/4)
  have rp : 0<r := lt_min (by norm_num) (by positivity)
  have r1 : r ≤ 1/2 := min_le_left .. 
  have rs : r ≤ s^2/4 := min_le_right ..
  refine ⟨V,Metric.isOpen_ball,hyV,Vη.trans inside,r,2*C,rp,by positivity,?_⟩
  intro y hy ξ ε cone
  have hU := inside (Vη hy)
  have hu := D.unit y hU
  have vy := axis y hU
  have smcone : Cone.InCone D K (1/2) ε y ξ :=
    ⟨cone.1.trans r1,cone.2.1,cone.2.2.1.trans r1,cone.2.2.2⟩
  let t := Real.sqrt (Cone.scale D ε y ξ)
  obtain ⟨tp,t1,a,ha,ay,orig,flip⟩ := rescale D hK (V1 hy) smcone hu
  change 0 ≤ t at tp
  change ray (D.v y) (t,a) = _ at orig
  change ray (D.v y) (-t,a) = _ at flip
  rw [vy] at orig flip
  have st : t^2 = Cone.scale D ε y ξ := Real.sq_sqrt (by unfold Cone.scale; linarith [sq_nonneg (inner ℝ (D.v y) ξ),cone.2.1])
  have ts : t∈Metric.ball (0:ℝ) s := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg tp]
    have bx := abs_real_inner_le_norm (D.v y) ξ
    rw [hu,one_mul] at bx
    have xr := bx.trans cone.1
    have xx : (inner ℝ (D.v y) ξ)^2 ≤ r := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) xr 2
      rw [sq_abs] at hh
      nlinarith
    unfold Cone.scale at st
    nlinarith [cone.2.2.1,sq_pos_of_pos hs]
  have ba : a∈H := ⟨ha,show a.1∈Metric.closedBall y₀ η by rw [ay]; exact Vη hy⟩
  have b := rad ts a ba
  let F (z : State m q) := (R z).1
  have hf : DifferentiableAt ℝ F ((y,ξ),ε) := orig ▸ b.diff
  have bt : HasFDerivAt (fun z => F ((z,ξ),ε)) (td F ((y,ξ),ε)) y := by
    have d := hf.hasFDerivAt.comp (f:=fun z : Vec m => ((z,ξ),ε)) y (((hasFDerivAt_id y).prodMk (hasFDerivAt_const ξ y)).prodMk (hasFDerivAt_const ε y))
    exact d
  have nt : HasFDerivAt (fun z => F ((y,z),ε)) (nd F ((y,ξ),ε)) ξ := by
    have d := hf.hasFDerivAt.comp (f:=fun z : Vec (q+1) => ((y,z),ε)) ξ (((hasFDerivAt_const y ξ).prodMk (hasFDerivAt_id ξ)).prodMk (hasFDerivAt_const ε ξ))
    exact d
  have B := b.mono (show C≤2*C by linarith)
  obtain ⟨_,size,par,base,top,fiber,crit,_⟩ := B
  simp only [orig,flip,abs_of_nonneg tp] at size par base top fiber crit
  have fourth : (2*C)*t^4 = (2*C) * (Cone.scale D ε y ξ)^2 := by rw [←st]; ring
  have cube : (2*C)*t^3 = (2*C) * Cone.scale D ε y ξ * t := by rw [←st]; ring
  refine ⟨size.trans_eq cube,par.trans_eq fourth,⟨_,nt.hasFDerivWithinAt,?_,?_⟩,
    ⟨_,bt.hasFDerivWithinAt,base.trans_eq cube⟩,?_,?_⟩
  · rw [vy,←st]
    exact top
  · intro z _
    exact ((nd F ((y,ξ),ε)).le_opNorm z).trans (mul_le_mul_of_nonneg_right fiber (norm_nonneg _))
  · rw [vy]
    exact crit.trans_eq fourth
  · have hn := b.normal
    simp only [orig,abs_of_nonneg tp] at hn
    let w := (R ((y,ξ),ε)).2
    have p := abs_real_inner_le_norm (D.v y) w
    rw [hu,one_mul] at p
    have cs := norm_sub_le w (inner ℝ (D.v y) w • D.v y)
    rw [norm_smul,Real.norm_eq_abs,hu,mul_one] at cs
    apply LE.le.trans _ cube.le
    change ‖w-inner ℝ (D.v y) w • D.v y‖ ≤ _
    change ‖w‖ ≤ _ at hn
    linarith

#print axioms split_of_factors
end EoS.R5.Fermi.Weighted

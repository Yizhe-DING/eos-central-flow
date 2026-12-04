module

public import EoS.R4Reference
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
noncomputable section
namespace EoS.R4
open Set Metric EoS.R3.Action

/-- A physical tracking tube with bounded action fits in a compact signed phase
box away from zero amplitude. The normal radius is selected before the step size. -/
theorem compact_tube (D : Data) (T : ℝ) (Y : ℝ → ℝ) (hT : 0 ≤ T) (sol : Flow D T Y)
    (M : ℝ) (_hM : 0 ≤ M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : Set Phase, IsCompact K ∧ K ⊆ omega D ∧
    ∀ δ E t : ℝ, ∀ p : Point, 0 < δ → E ∈ Icc 0 M → t ∈ Icc 0 T → p.x ≠ 0 →
      |p.r|+‖obs D (δ^2) p-refPath D Y E t‖ ≤ ρ → pack δ p ∈ K := by
  let base : Set Plane := (fun t => ((0:ℝ),Y t)) '' (Icc 0 T)
  have cy : ContinuousOn Y (Icc 0 T) := fun t ht => (sol t ht).1.continuousAt.continuousWithinAt
  have cb : IsCompact base := isCompact_Icc.image_of_continuousOn (continuousOn_const.prodMk cy)
  let safe : Set Plane := {y | 0 < meanSlope D y ∧ normalH D y.2 < 0}
  have os : IsOpen safe := (isOpen_lt continuous_const (mean_smooth D).continuous).inter
    (isOpen_lt ((normalH_smooth D).continuous.comp continuous_snd) continuous_const)
  have bs : base ⊆ safe := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(mean_sheet D _).symm ▸ slope_pos D _,(sol t ht).2⟩
  obtain ⟨rad,radpos,tube⟩ := cb.exists_cthickening_subset_open os bs
  let W := cthickening rad base
  have wc : IsCompact W := cb.cthickening
  let S : Set Plane := Icc 0 M ×ˢ Icc 0 T
  have sc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨N,hn⟩ := sc.bddAbove_image (ref_continuous (M:=M) hT sol).norm
  let b (y : Plane) := -(slope D y.2)*normalH D y.2
  let d (y : Plane) := (slope D y.2)^2
  have bpos {y : Plane} (hy : y ∈ W) : 0 < b y :=
    mul_pos_of_neg_of_neg (neg_neg_of_pos (slope_pos D _)) (tube hy).2
  have dpos (y : Plane) : 0 < d y := sq_pos_of_pos (slope_pos D _)
  have bc : Continuous b := by unfold b; fun_prop
  have dc : Continuous d := by unfold d; fun_prop
  let sca (y : Plane) := Real.sqrt (b y)
  have csca : Continuous sca := Real.continuous_sqrt.comp bc
  have sp {y : Plane} (hy : y ∈ W) : 0 < sca y := Real.sqrt_pos.mpr (bpos hy)
  have cdiv : ContinuousOn (fun y => (N+1)/sca y) W :=
    continuousOn_const.div csca.continuousOn (fun _ hw => (sp hw).ne')
  obtain ⟨A,hA⟩ := wc.bddAbove_image cdiv
  obtain ⟨B,hB,coerce⟩ := area_coercive 1 (by norm_num) (max 0 A) (le_max_left _ _)
  let shift (y : Plane) := center (b y) (d y) - center 1 1
  have cs : ContinuousOn shift W := by
    have hc : ContinuousOn (fun y : Plane => 2*b y/d y) W :=
      (continuous_const.mul bc).continuousOn.div dc.continuousOn (fun y _ => (dpos y).ne')
    exact ((hc.log (fun y hy => (div_pos (mul_pos (by norm_num) (bpos hy)) (dpos y)).ne')).div_const 2).sub continuousOn_const
  let domain : Set (Plane × Plane) := W ×ˢ (Icc (-B) B ×ˢ Icc (-B) B)
  have domc : IsCompact domain := wc.prod (isCompact_Icc.prod isCompact_Icc)
  let embed (s : ℝ) (v : Plane × Plane) : Phase :=
    (v.1.2,s*Real.exp (v.2.1+shift v.1),v.2.2*sca v.1/meanSlope D v.1)
  have emb (s : ℝ) : ContinuousOn (embed s) domain := by
    have hshr : ContinuousOn (fun v : Plane × Plane => shift v.1) domain :=
      cs.comp continuous_fst.continuousOn (fun _ hv => hv.1)
    have cm : Continuous (meanSlope D) := (mean_smooth D).continuous
    have csca' : Continuous (fun v : Plane × Plane => sca v.1) := csca.comp continuous_fst
    unfold embed
    apply ContinuousOn.prodMk (continuous_snd.comp continuous_fst).continuousOn
    apply ContinuousOn.prodMk
    · exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ((continuous_fst.comp continuous_snd).continuousOn.add hshr))
    · apply ContinuousOn.div
      · exact ((continuous_snd.comp continuous_snd).mul csca').continuousOn
      · exact (cm.comp continuous_fst).continuousOn
      · intro v hv; exact (tube hv.1).1.ne'
  let K := embed 1 '' domain ∪ embed (-1) '' domain
  have ks (s : ℝ) (hs : s ≠ 0) : embed s '' domain ⊆ omega D := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨div_pos (neg_pos.mpr (tube hv.1).2) (slope_pos D _),mul_ne_zero hs (Real.exp_pos _).ne'⟩
  let ρ := min 1 rad
  have pos : 0 < ρ := lt_min zero_lt_one radpos
  refine ⟨ρ,pos,K,(domc.image_of_continuousOn (emb 1)).union
    (domc.image_of_continuousOn (emb (-1))),union_subset (ks _ one_ne_zero) (ks _ (by norm_num)),?_⟩
  intro δ E t p hδ hE ht hx near
  let y : Plane := (p.r,p.z)
  let W₀ := refPath D Y E t
  let O := obs D (δ^2) p
  have nd : ‖O-W₀‖ ≤ ρ := by linarith only [near,abs_nonneg p.r]
  have rd : |p.r| ≤ ρ := by linarith only [near,norm_nonneg (O-W₀)]
  have yd : dist y (0,Y t) ≤ ρ := by
    rw [Prod.dist_eq,max_le_iff]
    refine ⟨by simpa [y,Real.dist_eq] using rd,?_⟩
    exact (norm_fst_le (O-W₀)).trans nd
  have yw : y ∈ W := mem_cthickening_of_dist_le y (0,Y t) rad base
    ⟨t,ht,rfl⟩ (yd.trans (min_le_right _ _))
  have phy : physical D (δ^2) p ≤ N+1 := by
    have wN : ‖W₀‖ ≤ N := hn (mem_image_of_mem _ (show (E,t) ∈ S from ⟨hE,ht⟩))
    have obs := (norm_snd_le (O-W₀)).trans nd
    have bound := (le_abs_self W₀.2).trans ((norm_snd_le W₀).trans wN)
    have po : physical D (δ^2) p - W₀.2 ≤ ρ := (le_abs_self (O-W₀).2).trans obs
    linarith [min_le_left (1:ℝ) rad]
  let l := Real.log (|p.x|/δ)
  let v := (D.s y-2)/δ
  let l₀ := l-shift y
  let v₀ := v/sca y
  have areaEq : physical D (δ^2) p=sca y*envF 1 l₀ v₀ := by
    unfold physical
    rw [Real.sqrt_sq hδ.le]
    have H := area_universal (bpos yw) (dpos y) l v
    dsimp only [l₀,shift]
    rw [show l-(center (b y) (d y)-center 1 1)=l-center (b y) (d y)+center 1 1 by ring]
    exact H
  have areaBound : envF 1 l₀ v₀ ≤ max 0 A := by
    apply le_trans _ (le_max_right _ _)
    apply le_trans _ (hA (mem_image_of_mem _ yw))
    apply (le_div_iff₀ (sp yw)).mpr
    rwa [mul_comm,←areaEq]
  obtain ⟨lc,vc⟩ := coerce 1 l₀ v₀ (by norm_num) (le_refl _) areaBound
  have indom : (y,l₀,v₀) ∈ domain := ⟨yw,abs_le.mp lc,abs_le.mp vc⟩
  have mt := mean_identity D p.r p.z
  have mn : meanSlope D y ≠ 0 := (tube yw).1.ne'
  have velo : v₀*sca y/meanSlope D y=p.r/δ := by
    dsimp only [v₀,v]
    rw [div_mul_cancel₀ _ (sp yw).ne']
    change (D.s (p.r,p.z)-2)/δ/meanSlope D y = _
    rw [←mt]
    field_simp
    rfl
  have amp : Real.exp (l₀+shift y)=|p.x|/δ := by
    rw [sub_add_cancel,Real.exp_log (div_pos (abs_pos.mpr hx) hδ)]
  by_cases positive : 0 < p.x
  · apply Or.inl
    refine ⟨(y,l₀,v₀),indom,?_⟩
    simp [embed,pack,amp,abs_of_pos positive,velo,y]
  · apply Or.inr
    refine ⟨(y,l₀,v₀),indom,?_⟩
    simp [embed,pack,amp,abs_of_nonpos (le_of_not_gt positive),velo,y,neg_div]

end EoS.R4

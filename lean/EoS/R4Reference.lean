module

public import EoS.R4Projection

@[expose] public section
noncomputable section
namespace EoS.R4
open Set MeasureTheory

theorem factor_deriv {D : Data} {T : ℝ} {Y : ℝ → ℝ} (hT : 0 ≤ T) (flow : Flow D T Y)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (factor D Y) (kappa D (Y t)*factor D Y t) (Icc 0 T) t := by
  let clip (v : ℝ) := min T (max 0 v)
  have hc : Continuous clip := by unfold clip; fun_prop
  have inside (v : ℝ) : clip v ∈ Icc 0 T := ⟨le_min hT (le_max_left _ _), min_le_left _ _⟩
  have fixed (v : ℝ) (hv : v ∈ Icc 0 T) : clip v=v := by
    simp [clip,max_eq_right hv.1,min_eq_right hv.2]
  have cy : ContinuousOn Y (Icc 0 T) := fun v hv => (flow v hv).1.continuousAt.continuousWithinAt
  let g (v : ℝ) := kappa D (Y (clip v))
  have cg : Continuous g := (kappa_smooth D).continuous.comp (cy.comp_continuous hc inside)
  have df := intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 t)
    cg.aestronglyMeasurable.stronglyMeasurableAtFilter (cg.continuousAt (x:=t))
  have eqn (v : ℝ) (hv : v ∈ Icc 0 T) :
      Real.exp (∫ τ in (0:ℝ)..v, g τ)=factor D Y v := by
    unfold factor; congr 1
    apply intervalIntegral.integral_congr
    intro w hw; rw [uIcc_of_le hv.1] at hw
    simp [g,fixed w ⟨hw.1,hw.2.trans hv.2⟩]
  have res := df.exp.hasDerivWithinAt.congr (fun w hw => (eqn w hw).symm) (eqn t ht).symm
  simpa only [eqn t ht,g,fixed t ht,mul_comm] using res

theorem ref_deriv {D : Data} {T : ℝ} {Y : ℝ → ℝ} (hT : 0 ≤ T) (flow : Flow D T Y)
    (E t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (refPath D Y E) (rhs D (refPath D Y E t)) (Icc 0 T) t := by
  have res := (flow t ht).1.hasDerivWithinAt.prodMk
    ((factor_deriv hT flow t ht).const_mul (physical D 1 ⟨Real.exp (-E),0,Y 0⟩))
  convert res using 1
  · rfl
  · dsimp [refPath,rhs]; congr 1; ring

theorem ref_continuous {D : Data} {T M : ℝ} {Y : ℝ → ℝ} (hT : 0 ≤ T) (flow : Flow D T Y) :
    ContinuousOn (fun p : Plane => refPath D Y p.1 p.2) (Icc 0 M ×ˢ Icc 0 T) := by
  have hz := (flow 0 (left_mem_Icc.mpr hT)).2
  have pos : 0<beta D (Y 0) := div_pos (neg_pos.mpr hz) (slope_pos D _)
  have y : ContinuousOn Y (Icc 0 T) := fun t h => (flow t h).1.continuousAt.continuousWithinAt
  have f : ContinuousOn (factor D Y) (Icc 0 T) :=
    fun t h => (factor_deriv hT flow t h).continuousWithinAt
  exact (y.comp continuous_snd.continuousOn (fun (p : Plane) (hp : p ∈ Icc 0 M ×ˢ Icc 0 T) => hp.2)).prodMk
    (((seed_smooth D pos).comp continuous_fst).continuousOn.mul
      (f.comp continuous_snd.continuousOn (fun (p : Plane) (hp : p ∈ Icc 0 M ×ˢ Icc 0 T) => hp.2)))

theorem reference_estimate {D : Data} {T M : ℝ} {Y : ℝ → ℝ} (hT : 0 ≤ T) (flow : Flow D T Y) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ E ∈ Icc 0 M, ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → t+h ≤ T →
    let W := refPath D Y E t
    ‖refPath D Y E (t+h)-W-h • rhs D W‖ ≤ L*h^2 ∧
    ∀ q : Plane, ‖q-W‖ ≤ 2 → ‖rhs D q-rhs D W‖ ≤ L*‖q-W‖ := by
  let S : Set Plane := Icc 0 M ×ˢ Icc 0 T
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨N,hn⟩ := hc.bddAbove_image (ref_continuous (M:=M) hT flow).norm
  let B := Metric.closedBall (0:Plane) (N+2)
  have hb : IsCompact B := isCompact_closedBall _ _
  have sub (e : ℝ) (he : e ∈ Icc 0 M) (u : ℝ) (hu : u ∈ Icc 0 T) :
      ‖refPath D Y e u‖ ≤ N := hn (mem_image_of_mem _ (show (e,u)∈S from ⟨he,hu⟩))
  obtain ⟨K,hK⟩ := (rhs_smooth D).contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0:Plane) (N+2)) hb
  obtain ⟨C,hC⟩ := hb.bddAbove_image (rhs_smooth D).continuous.norm.continuousOn
  let L := max 1 (max (K:ℝ) ((K:ℝ)*C))
  refine ⟨L,le_max_left _ _,?_⟩
  intro E he t h ht hh hend
  let y := refPath D Y E
  let S' := Icc t (t+h)
  have incl : S' ⊆ Icc 0 T := fun _ q => ⟨ht.trans q.1,q.2.trans hend⟩
  have ts : t∈S' := left_mem_Icc.mpr (by linarith)
  have es : t+h∈S' := right_mem_Icc.mpr (by linarith)
  have ball (v : ℝ) (hv : v ∈ S') : y v∈B := by
    rw [Metric.mem_closedBall,dist_zero_right]; linarith [sub E he v (incl hv)]
  have der (v : ℝ) (hv : v∈S') : HasDerivWithinAt y (rhs D (y v)) S' v :=
    (ref_deriv hT flow _ _ (incl hv)).mono incl
  have bound (v : ℝ) (hv : v ∈ S') : ‖rhs D (y v)‖ ≤ C := hC (mem_image_of_mem _ (ball v hv))
  have lip (v w : Plane) (hv : v∈B) (hw : w∈B) :
      ‖rhs D v-rhs D w‖ ≤ (K:ℝ)*‖v-w‖ := hK.norm_sub_le hv hw
  change _ ∧ _
  constructor
  · let f (v : ℝ) := y v - (v-t) • rhs D (y t)
    have df (v : ℝ) (hv : v∈S') : HasDerivWithinAt f (rhs D (y v)-rhs D (y t)) S' v := by
      simpa only [one_smul,f,Pi.sub_apply,id_eq] using! (der v hv).sub
        (((hasDerivAt_id v).sub_const t).hasDerivWithinAt.smul_const (rhs D (y t)))
    have bd (v : ℝ) (hv : v∈S') : ‖rhs D (y v)-rhs D (y t)‖ ≤ (K:ℝ)*C*h := by
      have hy := (convex_Icc t (t+h)).norm_image_sub_le_of_norm_hasDerivWithin_le der bound ts hv
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hv.1)] at hy
      have cp : 0 ≤ C := (norm_nonneg _).trans (bound t ts)
      have th : v-t ≤ h := by linarith [hv.2]
      exact (lip _ _ (ball v hv) (ball t ts)).trans (by
        calc
          _ ≤ (K:ℝ)*(C*h) := mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_left th cp)) K.coe_nonneg
          _ = _ := by ring)
    have out := (convex_Icc t (t+h)).norm_image_sub_le_of_norm_hasDerivWithin_le df bd ts es
    simp only [f,add_sub_cancel_left,sub_self,zero_smul,sub_zero, Real.norm_eq_abs,abs_of_nonneg hh] at out
    have e : y (t+h)-y t-h • rhs D (y t)=y (t+h)-h • rhs D (y t)-y t := by abel
    change ‖y (t+h)-y t-h • rhs D (y t)‖ ≤ _
    rw [e]; apply out.trans
    have hl : (K:ℝ)*C ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg h)]
  · intro q hq
    have qb : q∈B := by
      rw [Metric.mem_closedBall,dist_zero_right]
      have tri := norm_add_le (q-y t) (y t); rw [sub_add_cancel] at tri
      linarith [sub E he t (incl ts)]
    exact (lip _ _ qb (ball t ts)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))

end EoS.R4

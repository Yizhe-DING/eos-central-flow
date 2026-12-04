module
public import EoS.R4ActionTaylor
public import EoS.R5FlatSharpStep

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.SharpStep
open Set Filter EoS.R4.Action
open scoped ContDiff Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Jointly smooth scalar observables have a uniform cubic Taylor remainder
on each compact set of parameters, including nonsmoothly selected subsets. -/
theorem compact_taylor_two {f : ℝ × P → ℝ} (hf : ContDiff ℝ ∞ f)
    {K : Set P} (hk : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t p, 0 ≤ t → t ≤ 1/C → p ∈ K →
      |f (t,p) - f (0,p) - t*timeJet 1 f (0,p) - t^2/2*timeJet 2 f (0,p)| ≤ C*t^3 := by
  let c (j : ℕ) (p : P) := timeJet j f (0,p)
  have hc (j : ℕ) : ContDiff ℝ ∞ (c j) :=
    (contDiffOn_univ.mp (timeJet_smooth isOpen_univ hf.contDiffOn j)).comp
      (contDiff_const.prodMk contDiff_id)
  let r (z : ℝ × P) := f z - c 0 z.2 - z.1*c 1 z.2 - z.1^2/2*c 2 z.2
  have sm : ContDiff ℝ ∞ r :=
    ((hf.sub ((hc 0).comp contDiff_snd)).sub (contDiff_fst.mul ((hc 1).comp contDiff_snd))).sub
      (((contDiff_fst.pow 2).div_const 2).mul ((hc 2).comp contDiff_snd))
  have der (t : ℝ) (p : P) : HasDerivAt (fun s => r (s,p))
      (timeJet 1 f (t,p) - c 1 p - t*c 2 p) t := by
    have H := ((((timeJet_deriv isOpen_univ hf.contDiffOn 0 t p (mem_univ _)).sub_const
        (c 0 p)).sub ((hasDerivAt_id t).mul_const (c 1 p))).sub
      ((((hasDerivAt_id t).pow 2).div_const 2).mul_const (c 2 p)))
    convert H using 1 <;> simp [r,timeJet,Pi.sub_def]
  have jet_one (t : ℝ) (p : P) :
      timeJet 1 r (t,p) = timeJet 1 f (t,p) - c 1 p - t*c 2 p :=
    (timeJet_deriv isOpen_univ sm.contDiffOn 0 t p (mem_univ _)).unique (der t p)
  have jet_two (p : P) : timeJet 2 r (0,p) = 0 := by
    apply (timeJet_deriv isOpen_univ sm.contDiffOn 1 0 p (mem_univ _)).unique
    simp_rw [jet_one]
    have H := ((timeJet_deriv isOpen_univ hf.contDiffOn 1 0 p (mem_univ _)).sub_const
      (c 1 p)).sub ((hasDerivAt_id 0).mul_const (c 2 p))
    simpa [c,Pi.sub_def] using H
  obtain ⟨C,hC,bd⟩ := compact_flat (g := r) isOpen_univ hk (fun _ _ => mem_univ _)
    sm.contDiffOn 3 (by
      intro p _ j hj
      interval_cases j
      · simp [timeJet,r,c]
      · simp [jet_one,c]
      · exact jet_two p)
  exact ⟨C,hC, fun t p ht hsmall hp => (bd t p ht hsmall hp).2⟩

variable {m q : ℕ}

abbrev Parameters (m q : ℕ) := (Vec m × Vec m) × (Vec (q+1) × Vec (q+1))

private def position (y : Vec m) (u w : Vec (q+1)) (t : ℝ) : Pt m q :=
  (y,t • u + t^2 • w)

private def velocity (u w : Vec (q+1)) (t : ℝ) : Pt m q := (0,u+(2*t) • w)

private theorem position_deriv (y : Vec m) (u w : Vec (q+1)) (t : ℝ) :
    HasDerivAt (position y u w) (velocity u w t) t := by
  have H := (hasDerivAt_const t y).prodMk (((hasDerivAt_id t).smul_const u).add
    (((hasDerivAt_id t).pow 2).smul_const w))
  change HasDerivAt (fun s : ℝ => (y,s • u+s^2 • w)) _ _
  simpa [velocity,Pi.add_def] using H

private theorem velocity_deriv (u w : Vec (q+1)) (t : ℝ) :
    HasDerivAt (velocity (m := m) u w) (0,(2:ℝ) • w) t := by
  have H := (hasDerivAt_const t (0 : Vec m)).prodMk
    ((hasDerivAt_const t u).add (((hasDerivAt_id t).const_mul 2).smul_const w))
  change HasDerivAt (fun s : ℝ => ((0 : Vec m),u+(2*s) • w)) _ _
  simpa [velocity,Pi.add_def] using H

private abbrev horizontal (f : Pt m q → ℝ) (l : Vec m) := dir f (l,0)

private theorem horizontal_smooth {f : Pt m q → ℝ} (hf : ContDiff ℝ ∞ f) (l : Vec m) :
    ContDiff ℝ ∞ (horizontal f l) :=
  (hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const

private def kick (D : Data m q) (z : ℝ × Parameters m q) :=
  let p := z.2
  let X := position p.1.1 p.2.1 p.2.2 z.1
  horizontal D.g p.1.2 X + z.1^2 * horizontal D.h p.1.2 X

private theorem kick_smooth (D : Data m q) : ContDiff ℝ ∞ (kick D) := by
  have X : ContDiff ℝ ∞ (fun z : ℝ × Parameters m q =>
      position z.2.1.1 z.2.2.1 z.2.2.2 z.1) := by unfold position; fun_prop
  have l : ContDiff ℝ ∞ (fun z : ℝ × Parameters m q => (z.2.1.2,(0 : Vec (q+1)))) := by fun_prop
  have test (f : Pt m q → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞
      (fun z : ℝ × Parameters m q => horizontal f z.2.1.2 (position z.2.1.1 z.2.2.1 z.2.2.2 z.1)) :=
    ((hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).comp X).clm_apply l
  exact (test _ D.smoothG).add ((contDiff_fst.pow 2).mul (test _ D.smoothH))

private def lineDer (f : Pt m q → ℝ) (y : Vec m) (u w : Vec (q+1)) (t : ℝ) :=
  fderiv ℝ f (position y u w t) (velocity u w t)

private theorem line_der {f : Pt m q → ℝ} (hf : ContDiff ℝ ∞ f)
    (y : Vec m) (u w : Vec (q+1)) (t : ℝ) :
    HasDerivAt (fun t => f (position y u w t)) (lineDer f y u w t) t :=
  ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (position_deriv y u w t)

private theorem line_second {f : Pt m q → ℝ} (hf : ContDiff ℝ ∞ f)
    (y : Vec m) (u w : Vec (q+1)) (t : ℝ) :
    HasDerivAt (lineDer f y u w)
      (fderiv ℝ (fderiv ℝ f) (position y u w t) (velocity u w t) (velocity u w t) +
        fderiv ℝ f (position y u w t) (0,(2:ℝ) • w)) t :=
  ((((hf.fderiv_right (by simp : (∞ : WithTop ℕ∞)+1 ≤ ∞)).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt
    t (position_deriv y u w t)).clm_apply (velocity_deriv u w t)

private theorem kick_one (D : Data m q) (y l : Vec m) (u w : Vec (q+1)) (t : ℝ) :
    timeJet 1 (kick D) (t,((y,l),u,w)) =
      lineDer (horizontal D.g l) y u w t +
        (2*t * horizontal D.h l (position y u w t) + t^2 * lineDer (horizontal D.h l) y u w t) := by
  apply (timeJet_deriv isOpen_univ (kick_smooth D).contDiffOn 0 t _ (mem_univ _)).unique
  have H := (line_der (horizontal_smooth D.smoothG l) y u w t).add
    (((hasDerivAt_id t).pow 2).mul (line_der (horizontal_smooth D.smoothH l) y u w t))
  simpa [timeJet,kick,Pi.add_def,Pi.mul_def] using H

private theorem kick_two (D : Data m q) (y l : Vec m) (u w : Vec (q+1)) :
    timeJet 2 (kick D) (0,((y,l),u,w)) =
      fderiv ℝ (fderiv ℝ (horizontal D.g l)) (y,0) (0,u) (0,u) +
        fderiv ℝ (horizontal D.g l) (y,0) (0,(2:ℝ) • w) + 2 * horizontal D.h l (y,0) := by
  apply (timeJet_deriv isOpen_univ (kick_smooth D).contDiffOn 1 0 _ (mem_univ _)).unique
  simp_rw [kick_one]
  have H := (line_second (horizontal_smooth D.smoothG l) y u w 0).add
    ((((hasDerivAt_id (0:ℝ)).const_mul 2).mul (line_der (horizontal_smooth D.smoothH l) y u w 0)).add
      (((hasDerivAt_id (0:ℝ)).pow 2).mul (line_second (horizontal_smooth D.smoothH l) y u w 0)))
  simpa [position,velocity,Pi.add_def,Pi.mul_def] using H

private theorem evolved_jets (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet)
    (l : Vec m) (a : ℝ) (w : Vec (q+1)) :
    let p : Parameters m q := ((y,l),a • D.v y,w)
    kick D (0,p) = 0 ∧ timeJet 1 (kick D) (0,p) = 0 ∧
      timeJet 2 (kick D) (0,p) = a^2*dir D.s l y + 2*dir D.h (l,0) (y,0) := by
  dsimp only
  constructor
  · simpa only [kick,position,zero_smul,zero_pow (by decide : 2 ≠ 0),add_zero,zero_mul]
      using tangent_zero D y hy l
  constructor
  · rw [kick_one]
    simpa [lineDer,position,velocity,horizontal,dir] using tangent_normal_zero D y hy l (a • D.v y)
  · rw [kick_two]
    have zero := tangent_normal_zero D y hy l ((2:ℝ) • w)
    have two := tangent_normal_two D y hy l
    dsimp only at two
    rw [second_dir (smooth_dir D.smoothG _)] at two
    change fderiv ℝ (horizontal D.g l) (y,0) (0,(2:ℝ) • w) = 0 at zero
    change fderiv ℝ (fderiv ℝ (horizontal D.g l)) (y,0) (0,D.v y) (0,D.v y) = _ at two
    rw [zero,add_zero,show ((0,a • D.v y) : Pt m q) = a • (0,D.v y) by simp]
    simp only [map_smul,smul_apply,smul_eq_mul,two]
    dsimp only [horizontal,dir]
    ring

private theorem unit_test_bound (x : Vec m) (M : ℝ) (hm : 0 ≤ M)
    (hx : ∀ l : Vec m, ‖l‖ ≤ 1 → |inner ℝ l x| ≤ M) : ‖x‖ ≤ M := by
  by_cases h : x = 0
  · simpa [h] using hm
  have hn := norm_pos_iff.mpr h
  have l : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have H := hx _ l
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq] at H
  rwa [show ‖x‖⁻¹ * ‖x‖^2 = ‖x‖ by field_simp,abs_of_nonneg (norm_nonneg x)] at H

/-- Uniform local expansion of the horizontal component of the actual
Cartesian GD step. The scaled stable displacement need only be bounded. -/
theorem tangent_step (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K)
    (hopen : K ⊆ D.openSet) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ y a w, 0 ≤ δ → δ ≤ 1/C → y ∈ K → |a| ≤ B → ‖w‖ ≤ B →
      let ξ := δ • (a • D.v y) + δ^2 • w
      ‖((gd D (δ^2) (y,ξ)).1 - y) + δ^2 • (grad (hV D) y + (a^2/2) • grad D.s y)‖ ≤ C*δ^3 := by
  let L := Metric.closedBall (0 : Vec m) 1
  let N := Metric.closedBall (0 : Vec (q+1)) B
  obtain ⟨C,hC,bd⟩ := compact_taylor_two (kick_smooth D)
    ((hk.prod (isCompact_closedBall _ 1)).prod ((isCompact_closedBall _ B).prod (isCompact_closedBall _ B)))
  refine ⟨C,hC,?_⟩
  intro δ y a w hδ ht hy ha hw
  dsimp only
  apply unit_test_bound _ _ (by positivity)
  intro l hl
  have hyv := hopen hy
  let u := a • D.v y
  let p : Parameters m q := ((y,l),u,w)
  have hu : ‖u‖ ≤ B := by simpa [u,norm_smul,D.unit y hyv] using ha
  have hp : p ∈ (K ×ˢ L) ×ˢ (N ×ˢ N) :=
    ⟨⟨hy,by simpa [L,Metric.mem_closedBall] using hl⟩,
      by simpa [N,Metric.mem_closedBall] using hu,
      by simpa [N,Metric.mem_closedBall] using hw⟩
  have H := bd δ p hδ ht hp
  obtain ⟨zero,one,two⟩ := evolved_jets D y hyv l a w
  change kick D (0,p) = 0 at zero
  change timeJet 1 (kick D) (0,p) = 0 at one
  change timeJet 2 (kick D) (0,p) = _ at two
  rw [zero,one,two] at H
  rw [inner_add_right,gd_tangent,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    ← real_inner_comm l (grad (hV D) y),grad_pairing,← real_inner_comm l (grad D.s y),grad_pairing]
  have horiz : fderiv ℝ (hV D) y l = dir D.h (l,0) (y,0) := slice_tangent D.smoothH y l 0
  rw [horiz,← abs_neg]
  refine Eq.trans_le (congrArg abs ?_) H
  dsimp [kick,p,position,u,horizontal,dir]
  ring

#print axioms compact_taylor_two
#print axioms tangent_step

end EoS.R5.Flat.SharpStep

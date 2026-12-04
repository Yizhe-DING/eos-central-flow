module
public import EoS.R5FlatSharpTaylor
public import EoS.R5FlatVectorCenter

/- Target: expand the true Cartesian normal step, with its stable forcing,
through second order uniformly in all scaled normal directions. Progress:
Taylor jets in a fixed normal fiber. Next: use the stable projection to
center the graph and sum the geometric entry error. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.NormalTaylor
open Flat Flat.SharpStep Set
open EoS.R4.Action (timeJet timeJet_deriv)
open scoped ContDiff
variable {m q : ℕ}

private abbrev N (q : ℕ) := Vec (q+1)
private abbrev Params (m q : ℕ) := (Vec m × N q) × (N q × N q)

private def vert (f : Pt m q → ℝ) (y : Vec m) (l : N q) :=
  dir (fun x => f (y,x)) l

private def pos (u w : N q) (t : ℝ) := t • u+t^2 • w
private def vel (u w : N q) (t : ℝ) := u+(2*t) • w

private theorem dpos (u w : N q) (t : ℝ) :
    HasDerivAt (pos u w) (vel u w t) t := by
  change HasDerivAt (fun s : ℝ => s • u+s^2 • w) (u+(2*t) • w) t
  simpa [Pi.add_def] using (((hasDerivAt_id t).smul_const u).add
    (((hasDerivAt_id t).pow 2).smul_const w))

private theorem dvel (u w : N q) (t : ℝ) :
    HasDerivAt (vel u w) ((2:ℝ) • w) t := by
  change HasDerivAt (fun s : ℝ => u+(2*s) • w) ((2:ℝ) • w) t
  simpa [Pi.add_def] using ((hasDerivAt_const t u).add
    (((hasDerivAt_id t).const_mul 2).smul_const w))

private def lineDer (f : N q → ℝ) (u w : N q) (t : ℝ) :=
  fderiv ℝ f (pos u w t) (vel u w t)

private theorem dline {f : N q → ℝ} (hf : ContDiff ℝ ∞ f) (u w : N q) (t : ℝ) :
    HasDerivAt (fun s => f (pos u w s)) (lineDer f u w t) t :=
  ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (dpos u w t)

private theorem dline_two {f : N q → ℝ} (hf : ContDiff ℝ ∞ f) (u w : N q) (t : ℝ) :
    HasDerivAt (lineDer f u w)
      (fderiv ℝ (fderiv ℝ f) (pos u w t) (vel u w t) (vel u w t) +
       fderiv ℝ f (pos u w t) ((2:ℝ) • w)) t :=
  ((((hf.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt
    t (dpos u w t)).clm_apply (dvel u w t)

private theorem vsmooth {f : Pt m q → ℝ} (hf : ContDiff ℝ ∞ f) (y : Vec m) (l : N q) :
    ContDiff ℝ ∞ (vert f y l) := smooth_dir (hf.comp (contDiff_const.prodMk contDiff_id)) l

private def kick (D : Flat.Data m q) (z : ℝ × Params m q) :=
  let p := z.2
  let ξ := pos p.2.1 p.2.2 z.1
  vert D.g p.1.1 p.1.2 ξ+z.1^2*vert D.h p.1.1 p.1.2 ξ

private theorem kick_smooth (D : Flat.Data m q) : ContDiff ℝ ∞ (kick D) := by
  let val (f : Pt m q → ℝ) (z : ℝ × Params m q) :=
    vert f z.2.1.1 z.2.1.2 (pos z.2.2.1 z.2.2.2 z.1)
  have xs : ContDiff ℝ ∞ (fun z : ℝ × Params m q =>
    (z.2.1.1,pos z.2.2.1 z.2.2.2 z.1)) := by unfold pos; fun_prop
  have ls : ContDiff ℝ ∞ (fun z : ℝ × Params m q => ((0 : Vec m),z.2.1.2)) := by fun_prop
  have smooth (f : Pt m q → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (val f) := by
    unfold val vert
    simp_rw [slice_normal hf]
    exact ((hf.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).comp xs).clm_apply ls
  exact (smooth _ D.smoothG).add ((contDiff_fst.pow 2).mul (smooth _ D.smoothH))

private theorem jet_one (D : Flat.Data m q) (y : Vec m) (l u w : N q) (t : ℝ) :
    timeJet 1 (kick D) (t,((y,l),u,w)) =
      lineDer (vert D.g y l) u w t
      + (2*t*vert D.h y l (pos u w t)+t^2*lineDer (vert D.h y l) u w t) := by
  apply (timeJet_deriv isOpen_univ (kick_smooth D).contDiffOn 0 t _ (mem_univ _)).unique
  have H := (dline (vsmooth D.smoothG y l) u w t).add
    (((hasDerivAt_id t).pow 2).mul (dline (vsmooth D.smoothH y l) u w t))
  simpa [timeJet,kick,Pi.add_def,Pi.mul_def] using H

private theorem jet_two (D : Flat.Data m q) (y : Vec m) (l u w : N q) :
    timeJet 2 (kick D) (0,((y,l),u,w)) =
      fderiv ℝ (fderiv ℝ (vert D.g y l)) 0 u u +
      fderiv ℝ (vert D.g y l) 0 ((2:ℝ) • w) + 2*vert D.h y l 0 := by
  apply (timeJet_deriv isOpen_univ (kick_smooth D).contDiffOn 1 0 _ (mem_univ _)).unique
  simp_rw [jet_one]
  have H := (dline_two (vsmooth D.smoothG y l) u w 0).add
    ((((hasDerivAt_id (0:ℝ)).const_mul 2).mul (dline (vsmooth D.smoothH y l) u w 0)).add
      (((hasDerivAt_id (0:ℝ)).pow 2).mul (dline_two (vsmooth D.smoothH y l) u w 0)))
  simpa [pos,vel,Pi.add_def,Pi.mul_def] using H

private theorem linear (D : Flat.Data m q) (y : Vec m) (l u : N q) :
    fderiv ℝ (vert D.g y l) 0 u = inner ℝ l (Spectrum.hessian D y u) := by
  have sm : ContDiff ℝ ∞ (fun x => D.g (y,x)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  rw [real_inner_comm,Spectrum.hessian_inner]
  exact second_dir sm 0 l u

private theorem quadratic (D : Flat.Data m q) (y : Vec m) (l : N q) :
    fderiv ℝ (fderiv ℝ (vert D.g y l)) 0 (D.v y) (D.v y) = inner ℝ l (cubicVector D y) := by
  let g := fun x => D.g (y,x)
  let v := D.v y
  have sm : ContDiff ℝ ∞ g := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  change fderiv ℝ (fderiv ℝ (dir g l)) 0 v v = _
  rw [← second_dir (smooth_dir sm l),commute sm l v,commute (smooth_dir sm v) l v,
    real_inner_comm,Flat.cubicVector,Flat.grad_pairing]
  rfl

private theorem scalar_step (D : Flat.Data m q) (ε : ℝ) (y : Vec m) (ξ l : N q) :
    inner ℝ l (ξ - (gd D ε (y,ξ)).2) = vert D.g y l ξ+ε*vert D.h y l ξ := by
  have G : ContDiff ℝ ∞ (fun x => D.g (y,x)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have H : ContDiff ℝ ∞ (fun x => D.h (y,x)) := D.smoothH.comp (contDiff_const.prodMk contDiff_id)
  rw [show ξ-(gd D ε (y,ξ)).2=grad (fun x => loss D ε (y,x)) ξ by simp [gd],
    real_inner_comm,grad_pairing]
  unfold loss vert dir
  rw [fderiv_fun_add ((G.differentiable (by simp)) _) (((H.differentiable (by simp)) _).const_mul ε),
    fderiv_const_mul ((H.differentiable (by simp)) _) ε]
  rfl

/-- Uniform Taylor expansion of the unprojected actual normal gradient step,
including the pure critical cubic forcing, the stable linear response, and
the transverse tilt. The same coefficient is used by the frozen ψ_eff. -/
theorem normal_step (D : Flat.Data m q) {K : Set (Vec m)} (hk : IsCompact K)
    (sub : K ⊆ D.openSet) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ y a w, 0 ≤ δ → δ ≤ 1/C → y ∈ K → |a| ≤ B → ‖w‖ ≤ B →
      let ξ := δ • (a • D.v y)+δ^2 • w
      let g := VectorCenter.normalGrad D.h (y,0)
      let H := Spectrum.hessian D y
      ‖(ξ-(gd D (δ^2) (y,ξ)).2) - H ξ -
        δ^2 • ((a^2/2) • cubicVector D y+g)‖ ≤ C*δ^3 := by
  obtain ⟨C,hC,est⟩ := compact_taylor_two (kick_smooth D)
    ((hk.prod (isCompact_closedBall (0:N q) 1)).prod
      ((isCompact_closedBall (0:N q) B).prod (isCompact_closedBall (0:N q) B)))
  refine ⟨C,hC,?_⟩
  intro δ y a w hd hsmall hy ha hw
  let u := a • D.v y
  let ξ := pos u w δ
  let g := VectorCenter.normalGrad D.h (y,0)
  let H := Spectrum.hessian D y
  let R := (ξ-(gd D (δ^2) (y,ξ)).2) - H ξ - δ^2 • ((a^2/2) • cubicVector D y+g)
  change ‖R‖ ≤ C*δ^3
  have bound (l : N q) (hl : ‖l‖ ≤ 1) : |inner ℝ l R| ≤ C*δ^3 := by
    let p : Params m q := ((y,l),u,w)
    have hu : ‖u‖ ≤ B := by simpa [u,norm_smul,D.unit y (sub hy)] using ha
    have test := est δ p hd hsmall ⟨⟨hy,by simpa [Metric.mem_closedBall] using hl⟩,
      by simpa [Metric.mem_closedBall] using hu,by simpa [Metric.mem_closedBall] using hw⟩
    have gz : vert D.g y l 0 = 0 := by
      change fderiv ℝ _ _ l = 0
      rw [← grad_pairing,(D.flat y (sub hy)).2,inner_zero_left]
    have z : kick D (0,p) = 0 := by simp [kick,p,pos,gz]
    have one : timeJet 1 (kick D) (0,p) = inner ℝ l (H u) := by
      rw [jet_one]
      simpa [lineDer,pos,vel,H] using linear D y l u
    have two : timeJet 2 (kick D) (0,p) = a^2 * inner ℝ l (cubicVector D y) +
        2*inner ℝ l (H w) + 2*inner ℝ l g := by
      rw [jet_two]
      have tilt : vert D.h y l 0 = inner ℝ l g := by dsimp only [g,VectorCenter.normalGrad]; rw [real_inner_comm,grad_pairing]; rfl
      simp only [u,map_smul,smul_apply,smul_eq_mul,quadratic,linear,tilt,H]
      ring
    rw [z,one,two] at test
    have out : kick D (δ,p) = inner ℝ l (ξ-(gd D (δ^2) (y,ξ)).2) := (scalar_step D (δ^2) y ξ l).symm
    rw [out] at test
    have hx : H ξ = δ • H u+δ^2 • H w := by simp [ξ,pos]
    refine Eq.trans_le (congrArg abs ?_) test
    dsimp only [R]
    rw [hx]
    simp only [inner_sub_right,inner_add_right,real_inner_smul_right]
    ring
  by_cases zero : R=0
  · rw [zero,norm_zero]; positivity
  have hR : 0 < ‖R‖ := norm_pos_iff.mpr zero
  have l : ‖‖R‖⁻¹ • R‖ ≤ 1 := by simp [norm_smul,hR.ne']
  have e := bound _ l
  rwa [real_inner_smul_left,real_inner_self_eq_norm_sq,
    show ‖R‖⁻¹*‖R‖^2=‖R‖ by field_simp,abs_of_nonneg (norm_nonneg _)] at e

#print axioms normal_step
end EoS.R5.Cone.NormalTaylor

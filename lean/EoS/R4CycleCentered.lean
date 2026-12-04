module

public import EoS.R4CycleBregman

@[expose] public section
noncomputable section
namespace EoS.R4.Capture
open Set Filter Topology
open scoped ContDiff

theorem at_slice {P : Domain → Prop} {q : Domain} (ev : ∀ᶠ z in 𝓝 q, P z) :
    ∀ᶠ z in 𝓝 q, ∀ᶠ v in 𝓝 z.2, P (z.1,v) := by
  filter_upwards [ev.eventually_nhds] with z hz
  exact (continuous_const.prodMk continuous_id).continuousAt hz

private theorem dbreg {J : Domain → ℝ} {t : ℝ} {b : Plane}
    (h : DifferentiableAt ℝ J (t,b)) : HasFDerivAt (breg J t b) (0 : Plane →L[ℝ] ℝ) b := by
  have v := ((grad J (t,b)).hasFDerivAt.comp b ((hasFDerivAt_id b).sub_const b))
  have g := ((grad_slice h).sub_const (J (t,b))).sub v
  unfold breg
  simp only [map_sub]
  simpa [Function.comp_def,Pi.sub_def] using g

/-- Removal of the affine part at an exact fixed point preserves the sign of
the limiting Hessian. Regularity of the divided gradient comes from parameter
division and invertibility of the leading fast field. -/
theorem center {M V : Domain → Plane} {J G : Domain → ℝ} {C : ℝ → Plane} {o : Plane}
    (jc : ContDiffAt ℝ 5 J (0,o)) (gc : ContDiffAt ℝ 2 G (0,o))
    (vc : ContDiffAt ℝ 2 V (0,o)) (mc : ContDiffAt ℝ 2 M (0,o))
    (sc : ContDiffAt ℝ 4 C 0) (co : C 0=o)
    (fixc : ∀ᶠ t in 𝓝 0, M (t,C t)=C t)
    (vx : ∀ᶠ z in 𝓝 ((0:ℝ),o), M z=z.2+z.1 • V z)
    (gj : ∀ᶠ z in 𝓝 ((0:ℝ),o), J (z.1,M z)-J z=z.1^2*G z)
    (jz : grad J (0,o)=0) (gz : grad G (0,o)=0) (inv : Function.Surjective (grad V (0,o))) :
    ∃ B : Domain → ℝ, ContDiffAt ℝ 2 B (0,o) ∧ hess B (0,o)=hess G (0,o) ∧
    ∀ᶠ z in 𝓝 ((0:ℝ),o), z.1≠0 →
      breg J z.1 (C z.1) (M z)-breg J z.1 (C z.1) z.2 =
        z.1^2*breg B z.1 (C z.1) z.2 := by
  let g (z : Domain) := grad J (z.1,C z.1)
  have path : ContDiffAt ℝ 4 (fun t : ℝ => (t,C t)) 0 := contDiffAt_id.prodMk sc
  have sg : ContDiffAt ℝ 4 g (0,o) :=
    ((show ContDiffAt ℝ 4 (grad J) (0,C 0) by rw [co]; exact grad_smooth (n:=4) jc).comp 0 path).comp (0,o) contDiffAt_fst
  obtain ⟨smoothL,dv⟩ := divide_smooth (c:=o) 3 sg
  let L (t : ℝ) := divide g (t,o)
  have lsm : ContDiffAt ℝ 3 L 0 := smoothL.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have gradC : ∀ᶠ t in 𝓝 (0:ℝ), grad J (t,C t)=t • L t := by
    have e := (continuous_id.prodMk (continuous_const (y:=o))).continuousAt dv
    filter_upwards [e] with t ht
    simpa [g,L,co,jz] using ht
  let B (z : Domain) := G z-L z.1 (V z)
  have sl2 : ContDiffAt ℝ 2 L 0 := lsm.of_le (by norm_num)
  have ss : ContDiffAt ℝ 2 (fun z : Domain => L z.1) (0,o) := sl2.comp (0,o) contDiffAt_fst
  have sB : ContDiffAt ℝ 2 B (0,o) := gc.sub (ss.clm_apply vc)
  have identity : ∀ᶠ z in 𝓝 ((0:ℝ),o),
      breg J z.1 (C z.1) (M z)-breg J z.1 (C z.1) z.2=z.1^2*B z := by
    filter_upwards [gj,vx,continuous_fst.continuousAt gradC] with z hj hv hl
    unfold breg
    rw [hl,hv,map_sub,map_sub]
    simp only [map_add,map_smul,smul_apply,smul_eq_mul] at *
    rw [hv] at hj
    dsimp [B]
    linarith only [hj]
  have cont : Tendsto (fun t => (t,C t)) (𝓝 0) (𝓝 ((0:ℝ),o)) := by simpa [co] using path.continuousAt.tendsto
  let punct := 𝓝[≠] (0:ℝ)
  have stat : ∀ᶠ t in punct, B (t,C t)=0 ∧ grad B (t,C t)=0 := by
    have nb := cont ((at_slice identity).and ((jc.eventually (by norm_num)).and
      ((mc.eventually (by norm_num)).and (sB.eventually (by norm_num)))))
    filter_upwards [self_mem_nhdsWithin,(fixc.and nb).filter_mono nhdsWithin_le_nhds] with t tn h
    obtain ⟨fix,e,j,m,b⟩ := h
    have ht : t≠0 := tn
    have jf := j.differentiableAt (by norm_num)
    have mf := m.differentiableAt (by norm_num)
    have bf := b.differentiableAt (by norm_num)
    have Z := dbreg jf
    have dM : HasFDerivAt (breg J t (C t)) (0 : Plane →L[ℝ] ℝ) (M (t,C t)) := by rw [fix]; exact Z
    have cm := dM.comp (C t) (grad_slice mf)
    have left := cm.sub Z
    have right := (grad_slice bf).const_mul (t^2)
    change (fun v => breg J t (C t) (M (t,v))-breg J t (C t) v) =ᶠ[𝓝 (C t)] (fun v => t^2*B (t,v)) at e
    have hz := (left.congr_of_eventuallyEq e.symm).unique right
    have v := e.self_of_nhds
    dsimp only at v
    rw [fix,sub_self] at v
    refine ⟨(mul_eq_zero.mp v.symm).resolve_left (pow_ne_zero _ ht),?_⟩
    apply ContinuousLinearMap.ext
    intro x
    have h := congrArg (fun A : Plane →L[ℝ] ℝ => A x) hz
    simp only [ContinuousLinearMap.zero_comp,sub_zero,zero_apply,
      smul_apply,smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ ht)
  have scB := (grad_smooth (n:=1) sB).continuousAt
  have tending : Tendsto (fun t => grad B (t,C t)) punct (𝓝 (grad B (0,o))) :=
    (scB.tendsto.comp cont).mono_left nhdsWithin_le_nhds
  have gc0 : grad B (0,o)=0 := tendsto_nhds_unique tending
    (tendsto_const_nhds.congr' (stat.mono fun _ h => h.2.symm))
  have atZero : (fun p => B (0,p)) = fun p => G (0,p)-L 0 (V (0,p)) := rfl
  have d0 := (grad_slice (gc.differentiableAt (by norm_num))).sub
    ((L 0).hasFDerivAt.comp o (grad_slice (vc.differentiableAt (by norm_num))))
  have d1 := grad_slice (sB.differentiableAt (by norm_num))
  have eqd := d1.unique d0
  rw [gc0,gz,zero_sub] at eqd
  have L0 : L 0=0 := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u,hu⟩ := inv v
    have h := congrArg (fun W : Plane →L[ℝ] ℝ => W u) eqd
    change 0= -(L 0 (grad V (0,o) u)) at h
    rw [←hu]
    change L 0 (grad V (0,o) u)=0
    linarith
  refine ⟨B,sB,?_,?_⟩
  · rw [←hess_slice sB,←hess_slice gc,atZero,L0]
    simp
  · have stat' : ∀ᶠ t in 𝓝 (0:ℝ), t≠0 → B (t,C t)=0 ∧ grad B (t,C t)=0 :=
      eventually_nhdsWithin_iff.mp stat
    filter_upwards [identity,continuous_fst.continuousAt stat'] with z hz hs
    intro ht
    obtain ⟨v,d⟩ := hs ht
    rw [hz]; simp [breg,v,d]

end EoS.R4.Capture

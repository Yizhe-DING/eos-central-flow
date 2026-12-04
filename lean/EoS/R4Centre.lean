module

public import EoS.R4Projection
public import EoS.R4CycleCaptureStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Branch
open Set Filter Topology
open scoped ContDiff
open EoS.R3.Action

def sliceAction (D : Data) (p : Plane) := frozen D (0,p)
def frame (D : Data) (p : Plane) : CircleState := (beta D 0,Real.log p.1,p.2)

private theorem fr_smooth (D : Data) : ContDiffOn ℝ ∞ (frame D) {p : Plane | p.1≠0} :=
  contDiffOn_const.prodMk ((contDiffOn_fst.log (fun _ hp => hp)).prodMk contDiffOn_snd)

theorem sliceAction_smooth (D : Data) (h : normalH D 0<0) :
    ContDiffOn ℝ ∞ (sliceAction D) {p : Plane | p.1≠0} := by
  have hb : 0<beta D 0 := div_pos (neg_pos.mpr h) (slope_pos D)
  change ContDiffOn ℝ ∞ (fun p => slope D 0 * (phaseArea ∘ frame D) p) _
  exact contDiffOn_const.mul (physical_differentials.1.comp (fr_smooth D) (fun _ _ => hb))

theorem mean_positive (b l u : ℝ) (hb : 0<b) : 0<Hphase (b,l,u) := by
  let f (t : ℝ) := density (rotate t (wellFrame (b,l,u))).2.1
  have cf : Continuous f := by
    have d := density_smooth.continuous
    unfold f rotate; fun_prop
  have pos := intervalIntegral.integral_pos (f:=f) (show (0:ℝ)<2*Real.pi by positivity)
    cf.continuousOn (fun t _ => (density_pos _).le) ⟨0,left_mem_Icc.mpr (by positivity),density_pos _⟩
  exact div_pos (div_pos pos (by positivity)) (Real.sqrt_pos.mpr hb)

private theorem fr_apply (D : Data) {p : Plane} (hp : p.1≠0) (v : Plane) :
    fderiv ℝ (frame D) p v=(0,v.1/p.1,v.2) := by
  have l := (hasFDerivAt_fst (𝕜:=ℝ) (p:=p)).log hp
  have d := (hasFDerivAt_const (beta D 0) p).prodMk (l.prodMk (hasFDerivAt_snd (𝕜:=ℝ) (p:=p)))
  change HasFDerivAt (frame D) _ p at d
  rw [d.fderiv]; simp [div_eq_inv_mul]

theorem slice_grad (D : Data) (h : normalH D 0<0) (p v : Plane) (hp : p.1 ≠ 0) :
    fderiv ℝ (sliceAction D) p v =
    slope D 0 * Hphase (frame D p)*((p.1/2-beta D 0/p.1)*v.1+p.2*v.2) := by
  have hb : 0<beta D 0 := div_pos (neg_pos.mpr h) (slope_pos D)
  have op : IsOpen {p : Plane | p.1≠0} := isOpen_ne.preimage continuous_fst
  have df := ((fr_smooth D).contDiffAt (op.mem_nhds hp)).differentiableAt (by simp)
  have f := (physical_differentials.1.contDiffAt (cylinder_open.mem_nhds (show frame D p∈positiveCylinder from hb))).differentiableAt (by simp)
  have d := (f.hasFDerivAt.comp p df.hasFDerivAt).const_mul (slope D 0)
  change HasFDerivAt (sliceAction D) _ p at d
  rw [d.fderiv]
  simp only [smul_apply, smul_eq_mul,ContinuousLinearMap.comp_apply,fr_apply D hp]
  rw [(physical_differentials.2.2.2.2 _ hb).1]
  dsimp only [frame,Prod.fst,Prod.snd,drive]
  rw [show Real.exp (2*Real.log p.1) = p.1^2 by
    rw [two_mul,Real.exp_add,Real.exp_log_eq_abs hp,←sq,sq_abs]]
  field_simp; ring

theorem centre_hessian (D : Data) (h : normalH D 0<0) :
    let c : Plane := (root D,0)
    fderiv ℝ (sliceAction D) c=0 ∧ ∃ m : ℝ, 0<m ∧ ∀ v : Plane,
      fderiv ℝ (fderiv ℝ (sliceAction D)) c v v = m*(v.1^2+v.2^2) := by
  let c : Plane := (root D,0)
  have hc : 0<c.1 := root_pos D h
  have hb : 0<beta D 0 := div_pos (neg_pos.mpr h) (slope_pos D)
  have val : c.1^2=2*beta D 0 := by
    change (Real.sqrt _)^2=_
    rw [Real.sq_sqrt (div_nonneg (by linarith) (slope_pos D).le)]; unfold beta; ring
  have eqn : c.1/2-beta D 0/c.1=0 := by field_simp; linarith only [val]
  have zero : c.2=0 := rfl
  change fderiv ℝ (sliceAction D) c = 0 ∧ _
  constructor
  · apply ContinuousLinearMap.ext
    intro v; rw [slice_grad D h c v hc.ne',eqn,zero]; simp
  refine ⟨slope D 0*Hphase (frame D c),mul_pos (slope_pos D) (mean_positive _ _ _ hb),?_⟩
  intro v
  let path (t : ℝ) := c+t • v
  have P0 : path 0=c := by simp [path]
  have dp : HasDerivAt path v 0 := by
    simpa [path] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add c)
  have op : IsOpen {p : Plane | p.1≠0} := isOpen_ne.preimage continuous_fst
  have sc := (sliceAction_smooth D h).fderiv_of_isOpen op (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  have sd := (sc.contDiffAt (op.mem_nhds hc.ne')).differentiableAt (by simp)
  have jac := sd.hasFDerivAt.comp_hasDerivAt_of_eq 0 dp P0.symm
  have lhs := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 jac
  let F (t : ℝ) := frame D (path t)
  have df := ((fr_smooth D).contDiffAt (op.mem_nhds hc.ne')).differentiableAt (by simp)
  have dF := df.hasFDerivAt.comp_hasDerivAt_of_eq 0 dp P0.symm
  have sh := (physical_differentials.2.1.contDiffAt (cylinder_open.mem_nhds
    (show frame D c∈positiveCylinder from hb))).differentiableAt (by simp)
  have dh := sh.hasFDerivAt.comp_hasDerivAt_of_eq 0 dF (show frame D c=frame D (path 0) by rw [P0])
  have x := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 dp
  have u := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 dp
  change HasDerivAt (fun t => (path t).1) v.1 0 at x
  change HasDerivAt (fun t => (path t).2) v.2 0 at u
  have nz : (path 0).1≠0 := P0 ▸ hc.ne'
  have dq := (((x.div_const 2).sub ((hasDerivAt_const _ (beta D 0)).div x nz)).mul_const v.1).add
      (u.mul_const v.2)
  have rhs' := (dh.const_mul (slope D 0)).mul dq
  have near : (fun t => fderiv ℝ (sliceAction D) (path t) v) =ᶠ[𝓝 0] fun t =>
      slope D 0 * Hphase (frame D (path t))*(((path t).1/2-beta D 0/(path t).1)*v.1+(path t).2*v.2) := by
    filter_upwards [dp.continuousAt.eventually (op.mem_nhds (show path 0∈_ from nz))] with t ht
    exact slice_grad D h _ _ ht
  have H := lhs.unique (rhs'.congr_of_eventuallyEq near)
  change fderiv ℝ (fderiv ℝ (sliceAction D)) c v v = _ at H
  rw [H]
  dsimp only [Pi.add_apply,Pi.sub_apply,Pi.div_apply,Function.comp_apply,Pi.mul_apply]
  rw [P0,eqn,zero]; simp only [zero_mul,add_zero,mul_zero,zero_add]
  field_simp
  rw [val]; ring

end EoS.R4.Branch

module

public import EoS.R4Centre
public import EoS.R4CycleCentered
public import EoS.R4ActionPairLaw
public import EoS.R4CycleLinear

@[expose] public section
noncomputable section
namespace EoS.R4.Capture
open Set Filter Topology
open scoped ContDiff
open Branch

def centre (D : Data) : Plane := (root D,0)
def scale (t : ℝ) (p : Plane) : Plane := t • p
def one (D : Data) (q : Domain) := (scaledStep D q.1 (0,q.2)).2
def two (D : Data) (q : Domain) := (pairStep D q.1 (0,q.2)).2
def field (D : Data) := divide (two D)

theorem one_smooth (D : Data) : ContDiff ℝ ∞ (one D) := by
  exact ((scaled_smooth D).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).snd

theorem two_smooth (D : Data) : ContDiff ℝ ∞ (two D) := by
  have j : ContDiff ℝ ∞ (fun w : Domain => scaledStep D w.1 (0,w.2)) := (scaled_smooth D).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  exact ((scaled_smooth D).comp (contDiff_fst.prodMk j)).snd

theorem one_zero (D : Data) (p : Plane) : one D (0,p)=(-p.1,p.2) := by simp [one,scaled_zero]
theorem two_zero (D : Data) (p : Plane) : two D (0,p)=p := by simp [two,pair_zero]

theorem fixed_z (D : Data) (hd : OneDim D) (t : ℝ) (p : Phase) :
    (scaledStep D t p).1=p.1 := by
  have e := congrArg Sliding.Point.z (gd_unpack D t p)
  have f : loss D (t^2) (t*p.2.1) (t*p.2.2)=fun _ => loss D (t^2) (t*p.2.1) (t*p.2.2) 0 :=
    funext fun _ => hd .. 
  have d : deriv (loss D (t^2) (t*p.2.1) (t*p.2.2)) p.1=0 := by rw [f]; simp
  simpa only [gd,unpack,d,sub_zero] using e.symm

theorem one_gd (D : Data) (t : ℝ) (p : Plane) : planar D (t^2) (scale t p) = scale t (one D (t,p)) := by
  have h := gd_unpack D t (0,p)
  exact Prod.ext (congrArg Sliding.Point.x h) (congrArg Sliding.Point.r h)

theorem two_one (D : Data) (hd : OneDim D) (t : ℝ) (p : Plane) :
    two D (t,p)=one D (t,one D (t,p)) := by
  have v : scaledStep D t (0,p)=(0,one D (t,p)) := Prod.ext (fixed_z D hd ..) rfl
  change (scaledStep D t (scaledStep D t (0,p))).2=_
  rw [v]; rfl

theorem two_gd (D : Data) (hd : OneDim D) (t : ℝ) (p : Plane) :
    planar D (t^2) (planar D (t^2) (scale t p))=scale t (two D (t,p)) := by
  rw [one_gd,one_gd,two_one D hd]

theorem field_smooth (D : Data) (c : Plane) : ContDiffAt ℝ ∞ (field D) (0,c) :=
  contDiffAt_infty.mpr fun n => (divide_smooth n ((two_smooth D).contDiffAt.of_le (by simp))).1

theorem field_eq (D : Data) (c : Plane) : ∀ᶠ z in 𝓝 ((0:ℝ),c), two D z=z.2+z.1 • field D z := by
  simpa [field,two_zero] using (divide_smooth (c:=c) 0 ((two_smooth D).contDiffAt.of_le (by simp))).2

theorem field0 (D : Data) (p : Plane) (hp : p.1≠0) : field D (0,p)=
    (2*slope D 0*p.1*p.2,2*slope D 0*(beta D 0-p.1^2/2)) := by
  obtain ⟨_,x,_,u⟩ := raw_pair_jets D (0,p) hp
  have h := ((two_smooth D).differentiable (by simp) (0,p)).hasFDerivAt.comp_hasDerivAt
    (f:=fun t : ℝ => (t,p)) 0 ((hasDerivAt_id _).prodMk (hasDerivAt_const _ p))
  rw [field,divide_zero,timeD]
  exact h.unique (x.prodMk u.first)

theorem field_inv (D : Data) (h : normalH D 0<0) :
    (grad (field D) (0,centre D)).IsInvertible := by
  let o := centre D
  let A := slope D 0
  let a := root D
  have ha := root_pos D h
  have Apos := Branch.slope_pos D
  have pos : 0<2*A*a := mul_pos (mul_pos (by norm_num) Apos) ha
  have nz : o.1≠0 := ha.ne'
  have nb := continuous_fst.continuousAt.eventually_ne nz
  let J := grad (field D) (0,o)
  have S := grad_slice ((field_smooth D o).differentiableAt (by simp))
  have p (v : Plane) : J v = (2*A*a*v.2,-(2*A*a)*v.1) := by
    let l (s : ℝ) := o+s • v
    have d : HasDerivAt l v 0 := by simpa [l] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add o
    have l0 : l 0=o := by simp [l]
    have K := S.comp_hasDerivAt_of_eq 0 d l0.symm
    have near : (fun t => field D (0,l t)) =ᶠ[𝓝 0] fun t =>
      (2*A*(l t).1*(l t).2,2*A*(beta D 0-(l t).1^2/2)) := by
      have tend : Tendsto l (𝓝 0) (𝓝 o) := by simpa [l0] using d.continuousAt.tendsto
      filter_upwards [tend nb] with t ht using field0 D _ ht
    have X := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 d
    have Y := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 d
    have P := (((X.const_mul (2*A)).mul Y).prodMk ((((X.pow 2).div_const 2).const_sub (beta D 0)).const_mul (2*A)))
    have eq := K.unique (P.congr_of_eventuallyEq near)
    convert eq using 1
    simp [l0,o,centre,a]; ring
  have bij : Function.Bijective J := by
    constructor
    · intro u v eq; rw [p,p] at eq
      apply Prod.ext
      · exact mul_left_cancel₀ (neg_ne_zero.mpr pos.ne') (congrArg Prod.snd eq)
      · exact mul_left_cancel₀ pos.ne' (congrArg Prod.fst eq)
    · intro v
      refine ⟨(-v.2/(2*A*a),v.1/(2*A*a)),?_⟩
      rw [p]; ext <;> dsimp <;> field_simp [show A≠0 from Apos.ne',show a≠0 from ha.ne']
  exact ⟨(LinearEquiv.ofBijective J.toLinearMap bij).toContinuousLinearEquiv,rfl⟩

theorem field_branch (D : Data) (h : normalH D 0<0) :
    ∃ C : ℝ → Plane, ContDiffAt ℝ ∞ C 0 ∧ C 0=centre D ∧
      ∀ᶠ t in 𝓝 0, two D (t,C t)=C t := by
  let o := centre D
  have s := field_smooth D o
  have inv := field_inv D h
  have pn : (∞:WithTop ℕ∞)≠0 := by simp
  let C := s.implicitFunction pn inv
  have co : C 0=o := s.implicitFunction_apply_self pn inv
  have cs : ContDiffAt ℝ ∞ C 0 := s.contDiffAt_implicitFunction pn inv
  have ce : Tendsto (fun t => (t,C t)) (𝓝 0) (𝓝 ((0:ℝ),o)) := by simpa [co] using (continuousAt_id.prodMk cs.continuousAt).tendsto
  have a2 : (root D)^2=2*beta D 0 := by
    rw [root,Real.sq_sqrt (div_pos (by linarith) (Branch.slope_pos D)).le]
    dsimp [beta]; ring
  have f0 : field D (0,o)=0 := by
    rw [field0 D o (root_pos D h).ne']
    simp [o,centre,a2]
  refine ⟨C,cs,co,?_⟩
  filter_upwards [s.eventually_apply_implicitFunction pn inv,ce (field_eq D o)] with t ht hv
  change field D (t,C t)=field D (0,o) at ht
  simpa [ht,f0] using hv

end EoS.R4.Capture

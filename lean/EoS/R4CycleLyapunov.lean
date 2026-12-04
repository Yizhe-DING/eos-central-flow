module

public import EoS.R4CycleScaled
public import EoS.R4CycleTrap

@[expose] public section
noncomputable section
namespace EoS.R4.Capture
open Set Filter Topology
open scoped ContDiff
open Branch
open EoS.R4.Action (Jet2)

/-- The first two useful coefficients of smooth parameter division. -/
private theorem divide_jet {H : Domain → ℝ} {w : Plane} {a : ℝ}
    (sm : ContDiffAt ℝ ∞ H (0,w)) (jet : Jet2 (fun t => H (t,w)) 0 0 a) :
    divide H (0,w)=0 ∧ divide (divide H) (0,w)=a/2 := by
  let f (t : ℝ) := H (t,w)
  let k (t : ℝ) := divide H (t,w)
  have der (F : Domain → ℝ) (s : DifferentiableAt ℝ F (0,w)) :
      HasDerivAt (fun t : ℝ => F (t,w)) (timeD F (0,w)) 0 :=
    s.hasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ => (t,w)) 0 ((hasDerivAt_id _).prodMk (hasDerivAt_const _ w))
  have k0 : k 0=0 := by rw [show k 0=timeD H (0,w) from divide_zero ..]; exact (der H (sm.differentiableAt (by simp))).unique jet.first
  have smk : ContDiffAt ℝ ∞ (divide H) (0,w) := contDiffAt_infty.mpr fun n => (divide_smooth n (sm.of_le (by simp))).1
  have sk := smk.comp (0:ℝ) (contDiffAt_id.prodMk (contDiffAt_const (c:=w)))
  obtain ⟨_,jk⟩ := Jet2.of_smooth sk (der (divide H) (smk.differentiableAt (by simp)))
  have product := Jet2.time.mul jk
  have ev := (divide_smooth (c:=w) 0 (sm.of_le (by simp))).2
  have lin := (continuous_id.prodMk (continuous_const (y:=w))).continuousAt ev
  have fe : f=ᶠ[𝓝 0] fun t => t*k t := by
    filter_upwards [lin] with t h
    change H (t,w)=H (0,w)+t*divide H (t,w) at h
    rw [jet.val0] at h; simpa [f,k] using h
  have fde := fe.deriv
  have eq := jet.second.unique (product.second.congr_of_eventuallyEq fde)
  refine ⟨k0,?_⟩
  rw [divide_zero]; dsimp at eq; linarith

theorem lyapunov (D : Data) (hd : OneDim D) (hh : normalH D 0<0) :
    ∃ J G : Domain → ℝ, ContDiffAt ℝ 5 J (0,centre D) ∧ ContDiffAt ℝ 2 G (0,centre D) ∧
      (∀ᶠ q in 𝓝 ((0:ℝ),centre D), J (q.1,two D q)-J q=q.1^2*G q) ∧
      (fun p => J (0,p))=ᶠ[𝓝 (centre D)] sliceAction D ∧
      (fun p => G (0,p))=ᶠ[𝓝 (centre D)] fun p => 2*kappa D 0*sliceAction D p := by
  obtain ⟨U,us,jets⟩ := pair_action_jet D
  let o := centre D
  let J (q : Domain) := sliceAction D q.2+q.1*U (0,q.2)
  let H (q : Domain) := J (q.1,two D q)-J q
  let G := divide (divide H)
  have hb : 0<beta D 0 := div_pos (neg_pos.mpr hh) (Branch.slope_pos D)
  have sJ (p : Plane) (hp : p.1≠0) : ContDiffAt ℝ ∞ J (0,p) := by
    have si := (sliceAction_smooth D hh).contDiffAt (isOpen_ne_fun continuous_fst continuous_const |>.mem_nhds hp)
    have su := us.contDiffAt ((omega_open D).mem_nhds (show ((0,p):Phase)∈omega D from ⟨hb,hp⟩))
    exact (si.comp (0,p) contDiffAt_snd).add (contDiffAt_fst.mul (su.comp (0,p) (contDiffAt_const.prodMk contDiffAt_snd)))
  have sH (p : Plane) (hp : p.1≠0) : ContDiffAt ℝ ∞ H (0,p) := by
    have hs : ContDiffAt ℝ ∞ J (0,two D (0,p)) := by rw [two_zero]; exact sJ p hp
    exact (hs.comp (0,p) (contDiffAt_fst.prodMk (two_smooth D).contDiffAt)).sub (sJ p hp)
  have hj (p : Plane) (hp : p.1≠0) : Jet2 (fun t => H (t,p)) 0 0 (4*kappa D 0*sliceAction D p) := by
    have hz (t : ℝ) : pairStep D t (0,p)=(0,two D (t,p)) := by
      exact Prod.ext ((fixed_z D hd t _).trans (fixed_z D hd t _)) rfl
    have j := jets (0,p) (show ((0,p):Phase)∈omega D from ⟨hb,hp⟩)
    let T := Jet2.time
    have sum := j.add ((T.sq.mul (Jet2.const (2*kappa D 0))).mul (Jet2.const (sliceAction D p)))
    convert sum using 1
    · funext t
      dsimp only [H,J,T,id_eq]
      rw [hz]; dsimp [sliceAction]; ring
    all_goals ring
  have nz : o.1≠0 := (root_pos D hh).ne'
  obtain ⟨sk,eh⟩ := divide_smooth (c:=o) 4 ((sH o nz).of_le (by simp))
  obtain ⟨sg,ek⟩ := divide_smooth (c:=o) 3 sk
  have nb : ∀ᶠ q in 𝓝 ((0:ℝ),o), q.2.1≠0 :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually_ne nz
  refine ⟨J,G,(sJ o nz).of_le (by norm_num),sg.of_le (by norm_num),?_,?_,?_⟩
  · filter_upwards [nb,eh,ek] with q nonzero h1 h2
    have h := divide_jet (sH q.2 nonzero) (hj q.2 nonzero)
    rw [h.1] at h2
    have hh0 : H (0,q.2)=0 := (hj q.2 nonzero).val0
    rw [hh0,h2] at h1
    change H q=q.1^2*G q
    dsimp [G]; simp only [zero_add,smul_eq_mul] at h1; linarith only [h1]
  · exact .of_forall fun p => by simp [J]
  · filter_upwards [continuous_fst.continuousAt.eventually_ne nz] with p hp
    have h := (divide_jet (sH p hp) (hj p hp)).2
    change divide (divide H) (0,p)=_
    linarith only [h]

end EoS.R4.Capture

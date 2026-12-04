module
public import EoS.R5ConeCriticalStep
public import EoS.R4ActionTaylor

/- Goal: control the genuine even phase coefficients between adjacent
footpoints. Progress: smoothness by evaluating an even function on local
unit eigenvectors. Next: use compact bounds in the physical phase law. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Critical
open Flat (Vec Pt)
open Set Filter R4.Action
open scoped ContDiff Topology
variable {m q : ℕ}

private theorem even_field (D : Flat.Data m q) {f : Pt m q → ℝ} (hf : ContDiff ℝ ∞ f)
    (even : ∀ y v, f (y,-v) = f (y,v)) :
    ContDiffOn ℝ ∞ (fun y => f (y,D.v y)) D.openSet := by
  intro y hy
  obtain ⟨U,u,op,mem,_,reg,_,same⟩ := Flat.Spectrum.local_unit_eigenvector D y hy
  have sm := hf.contDiffAt (x:=(y,u y)) |>.comp y (contDiffAt_id.prodMk
    ((reg y mem).contDiffAt (op.mem_nhds mem)))
  apply (sm.congr_of_eventuallyEq _).contDiffWithinAt
  filter_upwards [op.mem_nhds mem] with z hz
  change f (z,D.v z) = f (z,u z)
  rcases (same z hz).2.2 with eq|eq
  · rw [eq]
  · rw [eq,even]

private theorem quartic_smooth (D : Flat.Data m q) : ContDiffOn ℝ ∞ (quartic D) D.openSet := by
  let F (z : ℝ × Pt m q) := D.g (z.2.1,z.1 • z.2.2)
  have sm : ContDiff ℝ ∞ F := D.smoothG.comp (by fun_prop)
  have eqn (p : Pt m q) (j : ℕ) :
      iteratedDeriv j (fun t => F (t,p)) = fun t => timeJet j F (t,p) := by
    induction j with
    | zero => rfl
    | succ k ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext (fun t => (timeJet_deriv isOpen_univ sm.contDiffOn k t p (mem_univ _)).deriv)
  let f (p : Pt m q) := iteratedDeriv 4 (fun t => F (t,p)) 0 / 24
  have sf : ContDiff ℝ ∞ f := by
    simp only [f,eqn]
    exact ((contDiffOn_univ.mp (timeJet_smooth isOpen_univ sm.contDiffOn 4)).comp
      (contDiff_const.prodMk contDiff_id)).div_const _
  have even (y : Vec m) (v : N q) : f (y,-v)=f (y,v) := by
    have e : (fun t => F (t,y,-v)) = (fun t => F (-t,y,v)) := by ext t; simp [F]
    dsimp only [f]
    rw [e,iteratedDeriv_comp_neg 4 (fun t => F (t,y,v)) 0]
    norm_num
  change ContDiffOn ℝ ∞ (fun y => (deriv^[4] (fun t : ℝ => D.g (y,t • D.v y))) 0 / 24) _
  simpa only [f,F,iteratedDeriv_eq_iterate] using even_field D sf even

private theorem tilt_hess_smooth (D : Flat.Data m q) : ContDiffOn ℝ ∞ (tiltHess D) D.openSet := by
  let f (p : Pt m q) := Flat.hess (fun z => D.h (p.1,z)) 0 p.2 p.2
  have H (y : Vec m) : ContDiff ℝ ∞ (fun z => D.h (y,z)) := D.smoothH.comp (contDiff_const.prodMk contDiff_id)
  let G (p : Pt m q × N q) := fderiv ℝ (fun z => test D.h (p.1,z)) p.2
  have sm : ContDiff ℝ ∞ G := by
    apply ContDiff.fderiv (m:=∞) (n:=∞) (f:=fun (p : Pt m q × N q) z => test D.h (p.1,z))
      (g:=Prod.snd) _ contDiff_snd (by simp)
    exact (test_smooth D.smoothH).comp (contDiff_fst.fst.prodMk contDiff_snd)
  have sf : ContDiff ℝ ∞ f := (sm.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_snd
  apply even_field D sf
  intro y v
  change Flat.SharpStep.dir (Flat.SharpStep.dir _ (-v)) (-v) _ =
    Flat.SharpStep.dir (Flat.SharpStep.dir _ v) v _
  rw [Flat.SharpStep.second_dir (H y),Flat.SharpStep.second_dir (H y)]
  simp

/-- Smoothness holds in the original spectral description even when the
specified representative of the eigenline has arbitrary sign changes. -/
theorem even_phase_fields (D : Flat.Data m q) :
    ContDiffOn ℝ ∞ (Flat.psiEff D) D.openSet ∧ ContDiffOn ℝ ∞ (linearTilt D) D.openSet := by
  have sc := Slaving.cubicVector_smooth D
  have sa : ContDiffOn ℝ ∞ (Slaving.coupling D) D.openSet :=
    (contDiffOn_const (c:=(1/2:ℝ))).smul (sc.sub ((Flat.Spectrum.topProjector_smooth D).clm_apply sc))
  obtain ⟨sg,sh⟩ := Slaving.graph_coefficients D
  have sq := quartic_smooth D
  constructor
  · have sm := sq.add ((sa.inner ℝ sg).div_const 2)
    apply sm.congr
    intro y hy
    have e := Slaving.effective_quartic D y hy
    change Flat.psiEff D y = (deriv^[4] (fun t : ℝ => D.g (y,t • D.v y))) 0 / 24 + _
    linarith
  · exact (tilt_hess_smooth D).add (contDiffOn_const.mul (sa.inner ℝ sh))

#print axioms even_phase_fields
end EoS.R5.Cone.Critical

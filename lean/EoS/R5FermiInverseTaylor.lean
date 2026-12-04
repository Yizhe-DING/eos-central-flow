module
public import EoS.R5FermiForceDivision

/-! R5-04. Expand the actual inverse chart after the complete Euler normal
translation in the short tangential impulse of order t². All coefficient
functions are jointly smooth germs. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Fermi.Weighted
open Flat.Division Filter Set
open scoped ContDiff Topology
variable {m q d : ℕ}

abbrev Signed (m q : ℕ) := ℝ × Param m q

def baseGrad (D : Data m q d) (ε : ℝ) (p : Pt m q) :=
  Robust.metricGrad D.metric (fun y => Flat.loss D.flat ε (y,p.2)) p.1

def shifted (D : Data m q d) (p : Signed m q) : Pt m q := (p.2.1,postLift D p)
def canonical (p : Signed m q) : State m q := ray (axis q) p

theorem reference_components (D : Data m q d) (ε : ℝ) (p : Pt m q) :
    Robust.step (reference D) ε p = (p.1 - baseGrad D ε p,post D ε p) := by
  have sg := D.flat.smoothG.comp ((contDiff_const (c:=p.1)).prodMk contDiff_id)
  have sh := D.flat.smoothH.comp ((contDiff_const (c:=p.1)).prodMk contDiff_id)
  have dg := sg.differentiable (by simp) p.2
  have dh := sh.differentiable (by simp) p.2
  have sum := dg.hasFDerivAt.add (dh.hasFDerivAt.const_smul ε)
  ext1
  · simp [Robust.step,reference,baseGrad]
  · change p.2 - Flat.grad (fun n => Flat.loss D.flat ε (p.1,n)) p.2+0 = _
    unfold post fiberForce Flat.loss
    simp_rw [Flat.grad_riesz]
    change HasFDerivAt (fun n => D.flat.g (p.1,n)+ε*D.flat.h (p.1,n)) _ p.2 at sum
    rw [sum.fderiv,map_add,map_smul,add_zero]
    rfl

/-- At every small signed radius, the expansion is centered at the *post*
normal point. The formula holds also for t=0, without dividing by the impulse. -/
theorem inverse_taylor_lift (D : Data m q d) (a : Param m q) (ha : a.1∈D.flat.openSet)
    {T : Signed m q → Vec d} (hT : ContDiffAt ℝ ∞ T (0,a))
    (tau : ∀ᶠ p in 𝓝 ((0:ℝ),a), impulseLift D p = p.1^2 • T p) :
    let A := fun p : Signed m q => fderiv ℝ D.chart.symm (D.chart (shifted D p)) (T p)
    ∃ Q : Signed m q → Pt m q, ContDiffAt ℝ ∞ Q (0,a) ∧ ContDiffAt ℝ ∞ A (0,a) ∧
    ∀ᶠ p in 𝓝 ((0:ℝ),a),
      (canonical p).1 ∈ D.chart.source ∧ shifted D p ∈ D.chart.source ∧
      remainder D (canonical p).2 (canonical p).1 =
        (p.1^2 • (A p).1 + baseGrad D (canonical p).2 (canonical p).1, p.1^2 • (A p).2) + p.1^4 • Q p := by
  let c : Signed m q := (0,a)
  let A (p : Signed m q) := fderiv ℝ D.chart.symm (D.chart (shifted D p)) (T p)
  let f (z : ℝ × Signed m q) := D.chart.symm (D.chart (shifted D z.2)+z.1 • T z.2)
  have hp := source_zero D ha
  have zero : shifted D c = (a.1,0) := by
    simp [shifted,c,postLift,ray,post,fiberForce,(D.flat.flat a.1 ha).2]
  have zero' : (canonical c).1=(a.1,0) := by simp [canonical,c,ray]
  have sh : ContDiffAt ℝ ∞ (shifted D) c := (contDiffAt_snd.fst).prodMk (smooth_lifts D a ha).2.1
  have cd := ((show ContDiffAt ℝ ∞ D.chart (shifted D c) from zero.symm ▸ chart_smooth D hp)).comp c sh
  have iz : ContDiffAt ℝ ∞ D.chart.symm (D.chart (shifted D c)) :=
    D.inverse_smooth.contDiffAt (D.chart.open_target.mem_nhds (D.chart.map_source (zero.symm ▸ hp)))
  have ca : ContDiffAt ℝ ∞ A c := ((iz.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).comp c cd).clm_apply hT
  have fg : ContDiffAt ℝ ∞ f (0,c) := by
    have e : D.chart (shifted D c)+(0:ℝ) • T c = D.chart (shifted D c) := by simp
    apply (e.symm ▸ iz).comp (f:=fun z : ℝ × Signed m q => D.chart (shifted D z.2)+z.1 • T z.2) (0,c)
    exact (cd.comp (0,c) contDiffAt_snd).add (contDiffAt_fst.smul (hT.comp (f:=Prod.snd) ((0:ℝ),c) contDiffAt_snd))
  obtain ⟨smooth,law⟩ := germ_taylor_two fg
  let sub (p : Signed m q) := (p.1^2,p)
  have ss : ContDiffAt ℝ ∞ sub c := (contDiffAt_fst.pow 2).prodMk contDiffAt_id
  have sc : sub c = (0,c) := by simp [sub,c]
  let Q := Flat.Division.remainder f 2 ∘ sub
  have sq : ContDiffAt ℝ ∞ Q c := (sc.symm ▸ smooth).comp c ss
  refine ⟨Q,sq,ca,?_⟩
  have near1 : ∀ᶠ p in 𝓝 c, shifted D p∈D.chart.source :=
    sh.continuousAt (D.chart.open_source.mem_nhds (zero.symm ▸ hp))
  have near0 : ∀ᶠ p in 𝓝 c, (canonical p).1∈D.chart.source :=
    (ray_smooth (axis q)).fst.continuous.continuousAt (D.chart.open_source.mem_nhds (zero'.symm ▸ hp))
  have line := ss.continuousAt.tendsto.eventually (sc.symm ▸ law)
  have reg : ∀ᶠ p in 𝓝 c, DifferentiableAt ℝ f (0,p) := by
    have sm₁ := (fg.of_le (by simp : (1:WithTop ℕ∞)≤∞)).eventually (by simp)
    have cc : ContinuousAt (fun p : Signed m q => ((0:ℝ),p)) c := continuousAt_const.prodMk continuousAt_id
    filter_upwards [cc.tendsto.eventually sm₁] with p h
    exact h.differentiableAt (by simp)
  filter_upwards [near0,near1,line,tau,reg] with p h₀ h₁ h hh rg
  refine ⟨h₀,h₁,?_⟩
  let z := D.chart (shifted D p)
  have iv := (D.inverse_smooth.contDiffAt (D.chart.open_target.mem_nhds (D.chart.map_source h₁))).differentiableAt (by simp)
  have di : HasFDerivAt D.chart.symm (fderiv ℝ D.chart.symm z) (z+(0:ℝ) • T p) := by simpa using iv.hasFDerivAt
  have der := di.comp_hasDerivAt (f:=fun t : ℝ => z+t • T p) 0
    (((hasDerivAt_id (0:ℝ)).smul_const (T p)).const_add z)
  have qi : quotient f (0,p) = A p := by
    rw [quotient_zero]
    have hj := rg.hasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ => (t,p)) 0
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) p))
    have hg : HasDerivAt (fun t => f (t,p)) (A p) 0 := by
      rw [one_smul] at der
      exact der
    exact hj.unique hg
  have physical := physical_split D h₀ (canonical p).2 h₁
  change gd D (canonical p).2 (D.chart (canonical p).1) = z+impulseLift D p at physical
  rw [hh] at physical
  have hzero : f (0,p)=shifted D p := by
    change D.chart.symm (z+(0:ℝ) • T p)=_
    rw [zero_smul,add_zero,D.chart.left_inv h₁]
  change f (p.1^2,p)=f (0,p)+p.1^2 • quotient f (0,p)+(p.1^2)^2 • Q p at h
  rw [hzero,qi,show (p.1^2)^2=p.1^4 by ring] at h
  unfold remainder
  rw [physical,← show f (p.1^2,p)=D.chart.symm (z+p.1^2 • T p) from rfl,h,reference_components]
  ext1 <;> simp only [shifted,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd]
  · change p.2.1 + p.1^2 • (A p).1 + p.1^4 • (Q p).1 - (p.2.1-baseGrad D (canonical p).2 (canonical p).1) = _
    dsimp [A,shifted]
    abel
  · change postLift D p + p.1^2 • (A p).2 + p.1^4 • (Q p).2 - postLift D p = _
    dsimp [A,shifted]
    abel

#print axioms inverse_taylor_lift
end EoS.R5.FermiCore

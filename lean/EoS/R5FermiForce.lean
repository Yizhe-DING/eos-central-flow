module
public import EoS.R5FermiHessian
public import EoS.R5FermiWeightedJets

/-! R5-04. Split the exact ambient force into its normal and tangential
parts. On every signed slaved ray the tangential impulse has zero value and
first derivative. The post-Euler normal fiber has a pure critical first jet. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Set Filter
open scoped ContDiff Topology
variable {m q d n : ℕ}

def ambientForce (D : Data m q d) (ε : ℝ) (p : Pt m q) :=
  Flat.grad D.g (D.chart p) + ε • Flat.grad D.h (D.chart p)
def fiberForce (D : Data m q d) (ε : ℝ) (p : Pt m q) :=
  Flat.grad (fun n => D.flat.g (p.1,n)) p.2 + ε • Flat.grad (fun n => D.flat.h (p.1,n)) p.2
def impulse (D : Data m q d) (ε : ℝ) (p : Pt m q) :=
  D.frame p.1 (fiberForce D ε p) - ambientForce D ε p
def post (D : Data m q d) (ε : ℝ) (p : Pt m q) := p.2 - fiberForce D ε p

private theorem gradient_sum (f h : Vec n → ℝ) (z : Vec n) (ε : ℝ)
    (df : DifferentiableAt ℝ f z) (dh : DifferentiableAt ℝ h z) :
    Flat.grad (fun t => f t+ε*h t) z = Flat.grad f z+ε • Flat.grad h z := by
  have eq := df.hasFDerivAt.add (dh.hasFDerivAt.const_smul ε)
  simp_rw [Flat.grad_riesz]
  rw [show (fun t => f t+ε*h t) = f + ε • h from rfl,eq.fderiv,map_add,map_smul]

theorem impulse_is_tangent (D : Data m q d) {p : Pt m q} (hp : p∈D.chart.source) (ε : ℝ)
    (u : Vec (q+1)) : inner ℝ (impulse D ε p) (D.frame p.1 u) = 0 := by
  have tz := D.chart.open_target.mem_nhds (D.chart.map_source hp)
  have f := normal_gradient D hp ε u
  have sg := D.flat.smoothG.comp ((contDiff_const (c:=p.1)).prodMk contDiff_id)
  have sh := D.flat.smoothH.comp ((contDiff_const (c:=p.1)).prodMk contDiff_id)
  rw [gradient_sum D.g D.h _ ε ((D.g_smooth.contDiffAt tz).differentiableAt (by simp))
    ((D.h_smooth.contDiffAt tz).differentiableAt (by simp))] at f
  unfold Flat.loss at f
  rw [gradient_sum (fun n => D.flat.g (p.1,n)) (fun n => D.flat.h (p.1,n)) _ ε
      (sg.differentiable (by simp) _) (sh.differentiable (by simp) _)] at f
  unfold impulse
  rw [inner_sub_left,(D.frame p.1).inner_map_map]
  exact sub_eq_zero.mpr f.symm

theorem physical_split (D : Data m q d) {p : Pt m q} (hp : p∈D.chart.source) (ε : ℝ)
    (hz : (p.1,post D ε p)∈D.chart.source) :
    gd D ε (D.chart p) = D.chart (p.1,post D ε p) + impulse D ε p := by
  have tz := D.chart.open_target.mem_nhds (D.chart.map_source hp)
  rw [gd,gradient_sum D.g D.h _ ε ((D.g_smooth.contDiffAt tz).differentiableAt (by simp))
    ((D.h_smooth.contDiffAt tz).differentiableAt (by simp))]
  change D.chart p - ambientForce D ε p = _
  rw [D.chart_eq p hp,D.chart_eq _ hz]
  change D.gamma p.1 + D.frame p.1 p.2 - ambientForce D ε p =
    D.gamma p.1 + D.frame p.1 (p.2-fiberForce D ε p) + (D.frame p.1 (fiberForce D ε p)-ambientForce D ε p)
  rw [map_sub]
  abel

private theorem smooth_grad {f : Vec n → ℝ} {a : Vec n} (hf : ContDiffAt ℝ ∞ f a) :
    ContDiffAt ℝ ∞ (Flat.grad f) a := by
  let I := (InnerProductSpace.toDual ℝ (Vec n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have eq : Flat.grad f = I ∘ fderiv ℝ f := funext (Flat.grad_riesz f)
  rw [eq]
  exact I.contDiff.contDiffAt.comp a (hf.fderiv_right (by simp))

private theorem fiber_grad {f : Pt m q → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : Pt m q => Flat.grad (fun n => f (p.1,n)) p.2) := by
  let g (p : Pt m q) (n : Vec (q+1)) := f (p.1,n)
  have sg : ContDiff ℝ ∞ (Function.uncurry g) :=
    hf.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  have d := ContDiff.fderiv (m:=∞) (n:=∞) (f:=g) (g:=Prod.snd) sg contDiff_snd (by simp)
  simp_rw [Flat.grad_riesz]
  exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.comp d

/-- Smoothness is local to the supplied tube, with arbitrary tilt at a source
point. This permits division of the physical impulses as genuine smooth germs. -/
theorem smooth_forces (D : Data m q d) {p : Pt m q} (hp : p∈D.chart.source) (ε : ℝ) :
    ContDiffAt ℝ ∞ (fun z : Pt m q × ℝ => impulse D z.2 z.1) (p,ε) ∧
    ContDiffAt ℝ ∞ (fun z : Pt m q × ℝ => post D z.2 z.1) (p,ε) := by
  have hy : p.1∈D.flat.openSet := (D.source_eq ▸ hp).1
  have tz := D.chart.open_target.mem_nhds (D.chart.map_source hp)
  have cr := (chart_smooth D hp).comp (p,ε) contDiffAt_fst
  have sg := smooth_grad (D.g_smooth.contDiffAt tz)
  have sh := smooth_grad (D.h_smooth.contDiffAt tz)
  have sa := (sg.comp (p,ε) cr).add (contDiffAt_snd.smul (sh.comp (p,ε) cr))
  have sn := ((fiber_grad D.flat.smoothG).contDiffAt.comp (p,ε) contDiffAt_fst).add
    (contDiffAt_snd.smul ((fiber_grad D.flat.smoothH).contDiffAt.comp (p,ε) contDiffAt_fst))
  have sf := (D.frame_smooth.contDiffAt (D.flat.isOpen.mem_nhds hy)).comp (p,ε) contDiffAt_fst.fst
  exact ⟨(sf.clm_apply sn).sub sa,contDiffAt_fst.snd.sub sn⟩

/-- Weighted ray in physical coordinates. Stable directions and the tilt have
weight two. The slope x is a free signed small-amplitude parameter. -/
def fiberRay (v w : Vec (q+1)) (x t : ℝ) := (t*x) • v+t^2 • w

theorem force_ray_jets (D : Data m q d) {y : Vec m} (hy : y∈D.flat.openSet)
    (e x : ℝ) (w : Vec (q+1)) :
    let v := D.flat.v y
    let P := fun t => (y,fiberRay v w x t)
    impulse D 0 (P 0)=0 ∧ post D 0 (P 0)=0 ∧
    HasDerivAt (fun t => impulse D (t^2*e) (P t)) 0 0 ∧
    HasDerivAt (fun t => post D (t^2*e) (P t)) ((x*(1-D.flat.s y)) • v) 0 ∧
    HasDerivAt (fun t => ambientForce D (t^2*e) (P t)) (D.frame y ((x*D.flat.s y) • v)) 0 := by
  let v := D.flat.v y
  let P := fun t => (y,fiberRay v w x t)
  let z := D.chart (y,0)
  have hp := source_zero D hy
  have p0 : P 0=(y,0) := by simp [P,fiberRay]
  have z0 : z=D.gamma y := by simpa [z] using D.chart_eq (y,0) hp
  have tz := D.chart.open_target.mem_nhds (D.chart.map_source hp)
  have xder : HasDerivAt (fiberRay v w x) (x • v) 0 := by
    have d := (((hasDerivAt_id (0:ℝ)).mul_const x).smul_const v).add
      (((hasDerivAt_id (0:ℝ)).pow 2).smul_const w)
    simp at d
    exact d
  have derP := (hasDerivAt_const (0:ℝ) y).prodMk xder
  have scalar : HasDerivAt (fun t : ℝ => t^2*e) 0 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).pow 2).mul_const e
  have pder : HasDerivAt (fun t => D.chart (P t)) (D.frame y (x • v)) 0 := by
    have sm : DifferentiableAt ℝ D.chart (P 0) := p0 ▸ (chart_smooth D hp).differentiableAt (by simp)
    have h := sm.hasFDerivAt.comp_hasDerivAt 0 derP
    change HasDerivAt (fun t => D.chart (P t)) (fderiv ℝ D.chart (P 0) (0,x • v)) 0 at h
    simpa only [p0,chart_deriv_zero D hy,map_zero,zero_add] using h
  have H := Flat.Spectrum.hessian_eq D.flat y v
  have eig : Flat.Spectrum.hessian D.flat y v = D.flat.s y • v := H.trans (D.flat.eig y hy)
  have sc := smooth_grad (D.g_smooth.contDiffAt tz)
  have sh := smooth_grad (D.h_smooth.contDiffAt tz)
  let zk := fun t => D.chart (P t)
  have zk0 : zk 0=z := by change D.chart (P 0)=_; rw [p0]
  have ga := (show DifferentiableAt ℝ (Flat.grad D.g) (zk 0) from zk0.symm ▸ sc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 pder
  have ha := (show DifferentiableAt ℝ (Flat.grad D.h) (zk 0) from zk0.symm ▸ sh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 pder
  have amb := ga.add (scalar.smul ha)
  have amb' : HasDerivAt (fun t => ambientForce D (t^2*e) (P t)) (D.frame y ((x*D.flat.s y) • v)) 0 := by
    change HasDerivAt _ (fderiv ℝ (Flat.grad D.g) (zk 0) (D.frame y (x • v)) + _) 0 at amb
    rw [zk0,z0,hessian_normal D hy,map_smul,eig,smul_smul] at amb
    simp at amb
    rw [map_smul]
    exact amb
  let f := fun n => D.flat.g (y,n)
  let h := fun n => D.flat.h (y,n)
  have sf := D.flat.smoothG.comp ((contDiff_const (c:=y)).prodMk contDiff_id)
  have smh := D.flat.smoothH.comp ((contDiff_const (c:=y)).prodMk contDiff_id)
  have lin := (sf.fderiv_right (by simp : (∞:WithTop ℕ∞)+1≤∞)).differentiable (by simp) 0
  let I := (InnerProductSpace.toDual ℝ (Vec (q+1))).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have gN : HasFDerivAt (Flat.grad f) (Flat.Spectrum.hessian D.flat y) 0 := by
    have eq : Flat.grad f = I ∘ fderiv ℝ f := funext (Flat.grad_riesz f)
    rw [eq]; exact I.hasFDerivAt.comp _ lin.hasFDerivAt
  have hz : fiberRay v w x 0=0 := by simp [fiberRay]
  have hh : DifferentiableAt ℝ (Flat.grad h) (fiberRay v w x 0) := by
    rw [hz]; exact (smooth_grad smh.contDiffAt).differentiableAt (by simp)
  have gN' : HasFDerivAt (Flat.grad f) (Flat.Spectrum.hessian D.flat y) (fiberRay v w x 0) := hz.symm ▸ gN
  have fib := (gN'.comp_hasDerivAt 0 xder).add (scalar.smul (hh.hasFDerivAt.comp_hasDerivAt 0 xder))
  have fib' : HasDerivAt (fun t => fiberForce D (t^2*e) (P t)) ((x*D.flat.s y) • v) 0 := by
    simp only [map_smul,eig,smul_smul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,zero_smul,add_zero] at fib
    exact fib
  refine ⟨?_,?_,?_,?_,amb'⟩
  · change impulse D 0 (P 0) = 0
    simp [p0,impulse,fiberForce,ambientForce,(D.flat.flat y hy).2,grad_zero D hy]
  · change post D 0 (P 0) = 0
    simp [p0,post,fiberForce,(D.flat.flat y hy).2]
  · have hh := ((D.frame y).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 fib').sub amb'
    change HasDerivAt (fun t => impulse D (t^2*e) (P t)) (D.frame y ((x*D.flat.s y) • v)-D.frame y ((x*D.flat.s y) • v)) 0 at hh
    rw [sub_self] at hh
    exact hh
  · have hh := xder.sub fib'
    have fact : x • v-(x*D.flat.s y) • v=(x*(1-D.flat.s y)) • v := by rw [←sub_smul]; congr 1; ring
    rw [fact] at hh
    exact hh

#print axioms impulse_is_tangent
#print axioms physical_split
#print axioms smooth_forces
#print axioms force_ray_jets
end EoS.R5.FermiCore

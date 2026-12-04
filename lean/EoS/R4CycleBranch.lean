module

public import EoS.R4CycleMap

@[expose] public section
noncomputable section
namespace EoS.R4.Branch
open Filter Topology
open scoped ContDiff

def root (D : Data) := Real.sqrt (-2*normalH D 0/slope D 0)

theorem slope_pos (D : Data) : 0<slope D 0 := by
  obtain ⟨_,_,h,hb⟩ := D.slopeBounds
  exact h.trans_le (hb 0).1

theorem root_pos (D : Data) (h : normalH D 0<0) : 0<root D :=
  Real.sqrt_pos.mpr (div_pos (by linarith) (slope_pos D))

def partialJ (D : Data) := fderiv ℝ (residual D) (0,(root D,0)) ∘L
  ContinuousLinearMap.inr ℝ ℝ Plane

theorem partial_entries (D : Data) :
    partialJ D (1,0)=(0,-2*slope D 0*root D) ∧
    (partialJ D (0,1)).1=2*slope D 0*root D := by
  let a := root D
  let J := partialJ D
  have F := ((smooth_residual D).differentiable (by simp)).differentiableAt (x:=(0,(a,0))) |>.hasFDerivAt
  have ds := ((slice_smooth D.smoothS).differentiable (by simp)).differentiableAt (x:=0) |>.hasDerivAt
  have s0 : slice D.s 0=2 := D.sheet 0
  have line1 : HasDerivAt (fun u : ℝ => ((0:ℝ),(u,(0:ℝ)))) (0,(1,0)) a :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have line2 : HasDerivAt (fun u : ℝ => ((0:ℝ),(a,u))) (0,(0,1)) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have l1 := F.comp_hasDerivAt a line1
  have l2 := F.comp_hasDerivAt 0 line2
  change HasDerivAt (fun u => residual D (0,(u,0))) (J (1,0)) a at l1
  change HasDerivAt (fun u => residual D (0,(a,u))) (J (0,1)) 0 at l2
  have l1' : HasDerivAt (fun u => residual D (0,(u,0))) (0,-2*slope D 0*a) a := by
    simp_rw [zero_residual,s0]
    let E := hasDerivAt_id a
    have d := (((((E.pow 2).const_mul (1+(1-(2:ℝ))^2)).mul_const (deriv (slice D.s) 0)).div_const 2).neg).const_add (-2*deriv (slice D.h) 0)
    convert (hasDerivAt_const a (0:ℝ)).prodMk d using 1
    · funext u; ext <;> norm_num; ring
    · congr 1; dsimp [slope]; ring
  have f1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 l2
  have f1' : HasDerivAt (fun u => (residual D (0,(a,u))).1) (2*slope D 0*a) 0 := by
    simp_rw [zero_residual]
    have d := (((((ds.neg.const_add 1).pow 2).sub_const 1)).mul_const a)
    convert d using 1
    simp only [Pi.neg_apply,s0,slope]
    ring
  exact ⟨l1.unique l1',f1.unique f1'⟩

private theorem invertible (D : Data) (h : normalH D 0<0) : (partialJ D).IsInvertible := by
  let J := partialJ D
  let b := 2*slope D 0*root D
  have hb : 0<b := by dsimp [b]; positivity [slope_pos D,root_pos D h]
  obtain ⟨e1,e2⟩ := partial_entries D
  have e1' : J (1,0)=(0,-b) := by simpa [J,b] using e1
  have e2' : (J (0,1)).1=b := e2
  have decomp (p : Plane) : J p=p.1 • J (1,0)+p.2 • J (0,1) := by
    rw [←J.map_smul,←J.map_smul,←map_add]
    congr 1
    ext <;> simp
  have inj : Function.Injective J := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have hp1 := congrArg Prod.fst hp
    have hp2 := congrArg Prod.snd hp
    rw [decomp,e1'] at hp1 hp2
    change p.1*0+p.2*(J (0,1)).1=0 at hp1
    rw [e2'] at hp1
    have z : p.2=0 := by
      exact (mul_eq_zero.mp (by simpa using hp1 : p.2*b=0)).resolve_right hb.ne'
    change p.1*(-b)+p.2*(J (0,1)).2=0 at hp2
    rw [z] at hp2
    have x : p.1=0 := (mul_eq_zero.mp (by simpa using hp2 : p.1*(-b)=0)).resolve_right (neg_ne_zero.mpr hb.ne')
    exact Prod.ext x z
  have bij : Function.Bijective J := ⟨inj,LinearMap.surjective_of_injective (f:=J.toLinearMap) inj⟩
  exact ⟨(LinearEquiv.ofBijective J.toLinearMap bij).toContinuousLinearEquiv,rfl⟩

theorem smooth_root (D : Data) (h : normalH D 0<0) :
    ∃ P : ℝ → Plane, ContDiffAt ℝ ∞ P 0 ∧ P 0=(root D,0) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), residual D (t,P t)=0 := by
  let a := root D
  have hs := slope_pos D
  have sq : a^2= -2*normalH D 0/slope D 0 := Real.sq_sqrt (div_pos (by linarith) hs).le
  have base : residual D (0,(a,0))=0 := by
    rw [zero_residual,show slice D.s 0=2 from D.sheet 0]
    change (_, -2*normalH D 0-(1+(1-2)^2)*a^2*slope D 0/2)=(0,0)
    rw [sq]; ext <;> dsimp <;> field_simp [hs.ne'] <;> ring
  have sm := (smooth_residual D).contDiffAt (x:=(0,(a,0)))
  have pn : (∞:WithTop ℕ∞) ≠ 0 := by simp
  have ij := invertible D h
  exact ⟨_,sm.contDiffAt_implicitFunction pn ij,sm.implicitFunction_apply_self pn ij,
    (sm.eventually_apply_implicitFunction pn ij).mono fun _ ht => ht.trans base⟩

/-- Smooth local cycle in the original coordinates, including the general quintic remainder. -/
theorem branch : CycleBranchStatement := by
  intro D _ h
  let a := root D
  have hp := root_pos D h
  obtain ⟨P,Ps,P0,F⟩ := smooth_root D h
  have Pc := Ps.continuousAt
  have amp0 : amp D (0,(a,0))= -a := by simp [amp,mult,slice,D.sheet]; ring
  have S : ContinuousAt (fun t => amp D (t,P t)-(P t).1) 0 :=
    ((smooth_amp D).continuous.continuousAt.comp (continuousAt_id.prodMk Pc)).sub (continuous_fst.continuousAt.comp Pc)
  have different := S.eventually_ne (by rw [P0,amp0]; dsimp; linarith only [hp] : amp D (0,P 0)-(P 0).1≠0)
  refine ⟨fun t => (P t).1,fun t => (P t).2,continuous_fst.continuousAt.comp Pc,
    continuous_snd.continuousAt.comp Pc,congrArg Prod.fst P0,congrArg Prod.snd P0,?_⟩
  filter_upwards [F,different] with t ht diff
  intro tn
  change amp D (t,P t)-(P t).1 ≠ 0 at diff
  have xs := congrArg Prod.fst ht
  have ys := congrArg Prod.snd ht
  change amp D (t,next D (t,P t))-(P t).1=0 at xs
  change inc D (t,P t)+inc D (t,next D (t,P t))=0 at ys
  simp only [scaled_step]
  constructor
  · intro eqn
    have z := congrArg Prod.fst eqn
    change t*amp D (t,P t)=t*(P t).1 at z
    exact diff (sub_eq_zero.mpr (mul_left_cancel₀ tn z))
  · apply Prod.ext
    · change t*amp D (t,next D (t,P t))=t*(P t).1
      rw [sub_eq_zero.mp xs]
    · change (P t).2+t^2*inc D (t,P t)+t^2*inc D (t,next D (t,P t))=(P t).2
      linear_combination t^2*ys

end EoS.R4.Branch

module

public import EoS.R4CycleDetLimit

@[expose] public section
noncomputable section
namespace EoS.R4.Branch
open Filter Topology
open scoped ContDiff

def jac (D : Data) (t : ℝ) (p : Plane) :=
  fderiv ℝ (residual D) (t,p) ∘L ContinuousLinearMap.inr ℝ ℝ Plane

theorem scaled_return (D : Data) (t : ℝ) (p : Plane) :
    (planar D (t^2) ∘ planar D (t^2)) (pt t p)=
      (t*(p.1+(residual D (t,p)).1),p.2+t^2*(residual D (t,p)).2) := by
  simp only [Function.comp_apply,pt,scaled_step]
  simp only [residual,next]; congr 1 <;> ring

private theorem columns (D : Data) (t : ℝ) (p : Plane) (ht : t≠0) :
    let T := planar D (t^2)
    let L := fderiv ℝ (T ∘ T) (pt t p)
    let J := jac D t p
    L (1,0)=(1+(J (1,0)).1,t*(J (1,0)).2) ∧
    L (0,1)=(t*(J (0,1)).1,1+t^2*(J (0,1)).2) := by
  let T := planar D (t^2)
  let L := fderiv ℝ (T ∘ T) (pt t p)
  let J := jac D t p
  have sm := (smooth_planar D (t^2)).comp (smooth_planar D (t^2))
  have rt := (sm.differentiable (by simp) (pt t p)).hasFDerivAt
  have rs := ((smooth_residual D).differentiable (by simp) (t,p)).hasFDerivAt
  have dir (v w : ℝ) : L (t*v,w)=
      (t*(v+(J (v,w)).1),w+t^2*(J (v,w)).2) := by
    let l (s : ℝ) : Plane := (p.1+s*v,p.2+s*w)
    have X : HasDerivAt (fun s : ℝ => p.1+s*v) v 0 := by simpa using ((hasDerivAt_id (0:ℝ)).mul_const v).const_add p.1
    have Y : HasDerivAt (fun s : ℝ => p.2+s*w) w 0 := by simpa using ((hasDerivAt_id (0:ℝ)).mul_const w).const_add p.2
    have l0 : l 0=p := by simp [l]
    have r := rt.comp_hasDerivAt_of_eq 0 ((X.const_mul t).prodMk Y) (by simp [pt])
    have e := rs.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0:ℝ) t).prodMk (X.prodMk Y)) (by simp)
    change HasDerivAt (fun s => residual D (t,l s)) (J (v,w)) 0 at e
    have f := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 e
    have g := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 e
    have right := ((X.add f).const_mul t).prodMk (Y.add (g.const_mul (t^2)))
    apply r.unique
    apply right.congr_of_eventuallyEq
    exact .of_forall fun s => scaled_return D t (l s)
  have x := dir 1 0
  have y := dir 0 1
  have mul : (t*1,(0:ℝ))=t • ((1,0):Plane) := by ext <;> simp
  rw [mul,map_smul] at x
  constructor
  · apply Prod.ext
    · have h := congrArg Prod.fst x
      exact mul_left_cancel₀ ht (by simpa using h)
    · have h := congrArg Prod.snd x
      apply mul_left_cancel₀ ht
      change t*(L (1,0)).2=0+t^2*(J (1,0)).2 at h
      linarith only [h]
  · simpa using y

theorem asymptotic_sign {D : Data} (h1 : OneDim D) (hh : normalH D 0<0)
    {P : ℝ → Plane} (sm : ContDiffAt ℝ ∞ P 0) (p0 : P 0=(root D,0))
    (eqn : ∀ᶠ t in 𝓝 (0:ℝ), residual D (t,P t)=0) :
    ∀ᶠ t in punct,
      let T := planar D (t^2)
      let J := fderiv ℝ (T ∘ T) (pt t (P t))
      let a := (J (1,0)).1
      let b := (J (0,1)).1
      let c := (J (1,0)).2
      let d := (J (0,1)).2
      (a+d)^2 < 4*(a*d-b*c) ∧ (kappa D 0<0 → a*d-b*c<1) ∧
        (0<kappa D 0 → 1<a*d-b*c) := by
  let J (t : ℝ) := jac D t (P t)
  let A (t : ℝ) := (J t (1,0)).1
  let B (t : ℝ) := (J t (0,1)).1
  let C (t : ℝ) := (J t (1,0)).2
  let V (t : ℝ) := (J t (0,1)).2
  let d (t : ℝ) := 1+t^2*V t
  let G (t : ℝ) := (detReturn D t (P t)-1)/t^2
  have detlim := det_limit D h1 hh P sm p0 eqn
  change Tendsto G punct (𝓝 (2*kappa D 0)) at detlim
  have hj (v : Plane) : ContinuousAt (fun t => J t v) 0 := by
    have f := ((smooth_residual D).fderiv_right (m:=∞) (by simp)).continuous
    change ContinuousAt (fun t => fderiv ℝ (residual D) (t,P t) (0,v)) 0
    exact (f.continuousAt.comp (continuousAt_id.prodMk sm.continuousAt)).clm_apply continuousAt_const
  have lB : Tendsto B punct (𝓝 (2*slope D 0*root D)) := by
    have h := (continuous_fst.continuousAt.comp (hj (0,1))).continuousWithinAt (s:={(0:ℝ)}ᶜ)
    have val := (partial_entries D).2
    have eq : B 0=2*slope D 0*root D := by simpa [B,J,jac,p0,partialJ] using val
    exact eq ▸ (show Tendsto B punct (𝓝 (B 0)) from h)
  have lC : Tendsto C punct (𝓝 (-2*slope D 0*root D)) := by
    have h : Tendsto C punct (𝓝 (C 0)) := (continuous_snd.continuousAt.comp (hj (1,0))).continuousWithinAt
    have val := congrArg Prod.snd (partial_entries D).1
    have hh : C 0= -2*slope D 0*root D := by simpa [C,J,jac,p0,partialJ] using val
    rwa [hh] at h
  have lV : Tendsto V punct (𝓝 (V 0)) := (continuous_snd.continuousAt.comp (hj (0,1))).continuousWithinAt
  have lt0 : Tendsto (fun t : ℝ => t) punct (𝓝 0) := nhdsWithin_le_nhds
  have ld : Tendsto d punct (𝓝 1) := by simpa [d] using ((lt0.pow 2).mul lV).const_add 1
  have lA : Tendsto (fun t => A t/t) punct (𝓝 0) := by
    have hlim := lt0.mul (((detlim.sub lV).add (lB.mul lC)).div ld (by norm_num))
    apply (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa using hlim).congr'
    filter_upwards [self_mem_nhdsWithin,ld.eventually_ne (by norm_num : (1:ℝ)≠0)] with t tn hn
    have ht : t≠0 := tn
    obtain ⟨col1,col2⟩ := columns D t (P t) ht
    dsimp only [detReturn,det,G] at *
    rw [col1,col2]
    change t*((((1+A t)*d t-t*B t*(t*C t)-1)/t^2-V t+B t*C t)/d t)=_
    field_simp [ht,hn]
    dsimp [d]; ring
  have hlim := ((lA.sub (lt0.mul lV)).pow 2).add ((lB.mul lC).const_mul 4)
  have hneg : (0-0*V 0)^2+4*((2*slope D 0*root D)*(-2*slope D 0*root D))<0 := by
    have h := mul_pos (slope_pos D) (root_pos D hh)
    nlinarith only [sq_pos_of_pos h]
  have neg := hlim.eventually_lt_const hneg
  have sign (k : ℝ) (val : k=kappa D 0) : ∀ᶠ t in punct,
      (k<0 → G t<0) ∧ (0<k → 0<G t) := by
    subst k
    by_cases hn : kappa D 0<0
    · filter_upwards [detlim.eventually_lt_const (show 2*kappa D 0<0 by linarith)] with t ht
      exact ⟨fun _ => ht,fun hp => False.elim (by linarith)⟩
    by_cases hp : 0<kappa D 0
    · filter_upwards [detlim.eventually_const_lt (show 0<2*kappa D 0 by linarith)] with t ht
      exact ⟨fun hl => False.elim (by linarith),fun _ => ht⟩
    exact .of_forall fun _ => ⟨fun hl => False.elim (hn hl),fun hl => False.elim (hp hl)⟩
  filter_upwards [self_mem_nhdsWithin,neg,sign _ rfl] with t tn nh sg
  have ht : t≠0 := tn
  obtain ⟨col1,col2⟩ := columns D t (P t) ht
  dsimp only
  constructor
  · rw [col1,col2]
    change (1+A t + d t)^2 < 4*((1+A t)*d t-(t*B t)*(t*C t))
    change (A t/t-t*V t)^2+4*(B t*C t)<0 at nh
    have mul := mul_neg_of_neg_of_pos nh (sq_pos_of_ne_zero ht)
    field_simp [ht] at mul
    dsimp [d]; linarith only [mul]
  · constructor
    · intro hn
      have v := (div_lt_iff₀ (sq_pos_of_ne_zero ht)).mp (sg.1 hn)
      change detReturn D t (P t)<1
      linarith only [v]
    · intro hp
      have v := (div_pos_iff_of_pos_right (sq_pos_of_ne_zero ht)).mp (sg.2 hp)
      exact sub_pos.mp v

theorem cycle_linear : CycleLinearStatement := by
  intro D h1 hh
  obtain ⟨P,sm,p0,eqn⟩ := smooth_root D hh
  have spec := asymptotic_sign h1 hh sm p0 eqn
  have u0 : (P 0).1=root D := congrArg Prod.fst p0
  have a0 : amp D (0,P 0) = -root D := by rw [p0]; norm_num [amp,mult,slice,D.sheet]
  have cn := ((smooth_amp D).continuous.continuousAt.comp (continuousAt_id.prodMk sm.continuousAt)).sub (continuous_fst.continuousAt.comp sm.continuousAt)
  have distinct := cn.eventually_ne (show amp D (0,P 0)-(P 0).1 ≠ 0 by rw [a0,u0]; linarith only [root_pos D hh])
  have ev : ∀ᶠ t in punct, t≠0 ∧ amp D (t,P t)-(P t).1≠0 ∧ residual D (t,P t)=0 ∧
      (let T := planar D (t^2)
       let J := fderiv ℝ (T ∘ T) (pt t (P t))
       let a := (J (1,0)).1
       let b := (J (0,1)).1
       let c := (J (1,0)).2
       let d := (J (0,1)).2
       (a+d)^2<4*(a*d-b*c) ∧ (kappa D 0<0 → a*d-b*c<1) ∧ (0<kappa D 0 → 1<a*d-b*c)) := by
    filter_upwards [self_mem_nhdsWithin,(distinct.and eqn).filter_mono nhdsWithin_le_nhds,spec] with t ht hd hs
    exact ⟨ht,hd.1,hd.2,hs⟩
  obtain ⟨ρ,hρ,small⟩ := Metric.mem_nhdsWithin_iff.mp ev
  refine ⟨ρ^2/4,by positivity,?_⟩
  intro ε he hsmall
  let t := Real.sqrt ε
  have ht : 0<t := Real.sqrt_pos.mpr he
  have sq : t^2=ε := Real.sq_sqrt he.le
  have near : dist t 0<ρ := by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; nlinarith only [sq,hsmall,hρ,ht,sq_pos_of_pos hρ]
  obtain ⟨_,neq,eq,hs⟩ := small (show t ∈ Metric.ball 0 ρ ∩ ({(0:ℝ)}ᶜ : Set ℝ) from ⟨near,ht.ne'⟩)
  rw [←sq]
  refine ⟨pt t (P t),?_,?_,hs⟩
  · intro h
    have eq1 := congrArg Prod.fst h
    change (planar D (t^2) (t*(P t).1,(P t).2)).1=(t*(P t).1) at eq1
    rw [scaled_step] at eq1
    exact neq (sub_eq_zero.mpr (mul_left_cancel₀ ht.ne' eq1))
  · have ret := scaled_return D t (P t)
    rw [eq] at ret
    simpa [pt] using ret

end EoS.R4.Branch

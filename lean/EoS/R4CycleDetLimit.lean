module

public import EoS.R4CycleJacobian
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
noncomputable section
namespace EoS.R4.Branch
open Filter Topology
open scoped ContDiff

abbrev punct := 𝓝[≠] (0:ℝ)
def pt (t : ℝ) (p : Plane) : Plane := (t*p.1,p.2)
def detReturn (D : Data) (t : ℝ) (p : Plane) := det (fderiv ℝ (planar D (t^2) ∘ planar D (t^2)) (pt t p))

theorem quotient_limit {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0) :
    Tendsto (fun t => (f t-f 0)/t) punct (𝓝 a) := by
  simpa only [slope_fun_def_field,sub_zero] using h.tendsto_slope

theorem along {f : Plane → ℝ} {p : ℝ → Plane} {a b : ℝ} (hf : DifferentiableAt ℝ f (0,0))
    (p0 : p 0=(0,0)) (hp : HasDerivAt p (a,b) 0) :
    HasDerivAt (fun t => f (p t)) (a*dx f (0,0)+b*dy f (0,0)) 0 := by
  have K := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp p0.symm
  convert K using 1
  · rfl
  · exact (coordinate _ _ _).symm

theorem det_limit (D : Data) (hdim : OneDim D) (hh : normalH D 0<0)
    (P : ℝ → Plane) (sm : ContDiffAt ℝ ∞ P 0) (p0 : P 0=(root D,0))
    (eqn : ∀ᶠ t in 𝓝 (0:ℝ), residual D (t,P t)=0) :
    Tendsto (fun t => (detReturn D t (P t)-1)/t^2) punct (𝓝 (2*kappa D 0)) := by
  let a := root D
  let A := slope D 0
  let φ := slice D.φ 0
  let u (t : ℝ) := (P t).1
  let Q (t : ℝ) := next D (t,P t)
  let v (t : ℝ) := (Q t).1
  let p (t : ℝ) := pt t (P t)
  let q (t : ℝ) := pt t (Q t)
  have ss := smooth_next D
  have path : ContDiffAt ℝ ∞ (fun t => (t,P t)) 0 := contDiffAt_id.prodMk sm
  have smoothQ : ContDiffAt ℝ ∞ Q 0 := ss.2.contDiffAt.comp 0 path
  have q0 : Q 0=(-a,0) := by norm_num [Q,p0,next,amp,mult,slice,D.sheet,a]
  have pz : p 0=(0,0) := by simp [p,pt,p0]
  have qz : q 0=(0,0) := by simp [q,pt,q0]
  have u0 : u 0=a := congrArg Prod.fst p0
  have v0 : v 0= -a := congrArg Prod.fst q0
  have up : HasDerivAt u (deriv u 0) 0 := (contDiffAt_fst.comp 0 sm).differentiableAt (by simp) |>.hasDerivAt
  have vp : HasDerivAt v (deriv v 0) 0 := (contDiffAt_fst.comp 0 smoothQ).differentiableAt (by simp) |>.hasDerivAt
  let R (t : ℝ) := (P t).2
  let R' := deriv R 0
  have rp : HasDerivAt R R' 0 := (contDiffAt_snd.comp 0 sm).differentiableAt (by simp) |>.hasDerivAt
  have ip := (ss.1.contDiffAt.comp 0 path).differentiableAt (by simp) |>.hasDerivAt
  have qr : HasDerivAt (fun t => (Q t).2) R' 0 := by
    have H := rp.add (((hasDerivAt_id (0:ℝ)).pow 2).mul ip)
    convert H using 1 <;> first | rfl | simp
  have pd : HasDerivAt p (a,R') 0 := by
    have H := ((hasDerivAt_id 0).mul up).prodMk rp
    simpa [p,pt,u0,id_eq] using H
  have qd : HasDerivAt q (-a,R') 0 := by
    have H := ((hasDerivAt_id 0).mul vp).prodMk qr
    simpa [q,pt,v0,id_eq] using H
  obtain ⟨m0,mx,mr,_,_,_⟩ := values D
  have M := (smooth_mult D).differentiable (by simp) ((0,0):Plane)
  have mp := along M pz pd
  have mq := along M qz qd
  have ne := up.continuousAt.eventually_ne (show u 0≠0 from u0 ▸ (root_pos D hh).ne')
  have prod : (fun t => mult D (p t)*mult D (q t)) =ᶠ[𝓝 0] (fun _ => 1) := by
    filter_upwards [eqn,ne] with t eq ht
    have e := congrArg Prod.fst eq
    change (P t).1*mult D (p t)*mult D (q t)-(P t).1=0 at e
    exact (mul_left_cancel₀ ht) (show u t*(mult D (p t)*mult D (q t))=u t*1 by dsimp [u]; linarith only [e])
  have zero := ((mp.mul mq).congr_of_eventuallyEq prod.symm).unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  rw [pz,qz,m0,mx,mr] at zero
  have rv : R'=0 := by
    have eq : R'*slope D 0=0 := by linarith only [zero]
    exact (mul_eq_zero.mp eq).resolve_right (slope_pos D).ne'
  rw [rv,mx,zero_mul,add_zero] at mp
  rw [rv] at pd qd
  obtain ⟨us,vc,wc,ub,ux,vb,wb⟩ := ratio_data D
  have up' := along (us.differentiableAt (by simp)) pz pd
  have uq' := along (us.differentiableAt (by simp)) qz qd
  let K := 8*slice D.ψ 0-9*φ^2
  have dl0 : Tendsto (fun t => (m1 D (p t)-3*φ)/t) punct (𝓝 (a*K)) := by
    simpa [pz,ub,ux,K,φ] using quotient_limit up'
  have dl1 : Tendsto (fun t => (m1 D (q t)-3*φ)/t) punct (𝓝 (-a*K)) := by
    simpa [qz,ub,ux,K,φ] using quotient_limit uq'
  have cu : Tendsto u punct (𝓝 a) := u0 ▸ up.continuousAt.continuousWithinAt
  have cv : Tendsto v punct (𝓝 (-a)) := v0 ▸ vp.continuousAt.continuousWithinAt
  have ds : Tendsto (fun t => (u t+v t)/t) punct (𝓝 (-3*φ*a^2)) := by
    have d := quotient_limit mp
    rw [pz,m0] at d
    convert cu.mul d using 1
    · funext t; dsimp [u,v,Q,next,amp,p,pt]; ring
    · congr 1; dsimp [φ]; ring
  have ct : Tendsto (fun t : ℝ => t) punct (𝓝 0) := nhdsWithin_le_nhds
  have terms (w : ℝ → Plane) (hz : w 0=(0,0)) (hc : ContinuousAt w 0) :
      Tendsto (fun t => m1 D (w t)) punct (𝓝 (3*φ)) ∧
      Tendsto (fun t => m2 D (w t)) punct (𝓝 ((slope D 0)^2-rr D.s 0/2)) ∧
      Tendsto (fun t => h2 D (w t)) punct (𝓝 (-rr D.h 0)) := by
    have hw : Tendsto w punct (𝓝 ((0,0):Plane)) := hz ▸ hc.continuousWithinAt
    exact ⟨ub ▸ us.continuousAt.tendsto.comp hw,vb ▸ vc.tendsto.comp hw,wb ▸ wc.tendsto.comp hw⟩
  obtain ⟨mu,vu,wu⟩ := terms p pz pd.continuousAt
  obtain ⟨mv,vv,wv⟩ := terms q qz qd.continuousAt
  let F (i : ℝ → ℝ) (w : ℝ → Plane) (t : ℝ) :=
    i t*m1 D (w t)+t*(i t)^2*m2 D (w t)+t*h2 D (w t)
  have fu : Tendsto (F u p) punct (𝓝 (a*(3*φ))) := by simpa [F] using ((cu.mul mu).add ((ct.mul (cu.pow 2)).mul vu)).add (ct.mul wu)
  have fv : Tendsto (F v q) punct (𝓝 (-a*(3*φ))) := by simpa [F] using ((cv.mul mv).add ((ct.mul (cv.pow 2)).mul vv)).add (ct.mul wv)
  have lim := (((((((ds.mul_const (3*φ)).add (cu.mul dl0)).add (cv.mul dl1)).add
    ((cu.pow 2).mul vu)).add ((cv.pow 2).mul vv)).add wu).add wv).add (fu.mul fv)
  have csq : a^2= -2*normalH D 0/slope D 0 := Real.sq_sqrt (div_pos (by linarith) (slope_pos D)).le
  have drift : 2*kappa D 0 =
      -3*φ*a^2*(3*φ)+a*(a*K)+ -a*(-a*K)+a^2*((slope D 0)^2-rr D.s 0/2)+
      (-a)^2*((slope D 0)^2-rr D.s 0/2)+ -rr D.h 0+ -rr D.h 0 + a*(3*φ)*(-a*(3*φ)) := by
    have hy : (fun z => D.h (0,z))=fun _ => D.h (0,0) := by
      funext z; simpa [loss] using hdim 1 0 0 z
    have hz : speed D 0=0 := by simp [speed,hy]
    unfold kappa
    rw [hz,zero_mul,zero_div,add_zero]
    dsimp [K,φ]
    rw [←csq]
    ring
  rw [drift]
  apply lim.congr'
  have pnz := mp.continuousAt.eventually_ne (show mult D (p 0) ≠ 0 by rw [pz,m0]; norm_num)
  have qnz := mq.continuousAt.eventually_ne (show mult D (q 0) ≠ 0 by rw [qz,m0]; norm_num)
  filter_upwards [self_mem_nhdsWithin,(prod.and (pnz.and qnz)).filter_mono nhdsWithin_le_nhds] with t tn h
  have ne' : t≠0 := tn
  have step1 : planar D (t^2) (p t)=q t := scaled_step D t _ _
  have j := fderiv_comp (pt t (P t)) ((smooth_planar D (t^2)).differentiable (by simp) _)
    ((smooth_planar D (t^2)).differentiable (by simp) _)
  rw [detReturn,j,det_comp,show pt t (P t)=p t from rfl,step1,det_step D _ _ h.2.2,det_step D _ _ h.2.1]
  have cross : mult D (p t)*mult D (q t)=1 := h.1
  have cp : ratio D (t^2) (p t)=1+t*F u p t := by unfold ratio F; change 1+(t*u t)*_+(t*u t)^2*_+_= _; ring
  have cq : ratio D (t^2) (q t)=1+t*F v q t := by unfold ratio F; change 1+(t*v t)*_+(t*v t)^2*_+_= _; ring
  rw [cp,cq]
  rw [show mult D (q t)*(1+t*F v q t)*(mult D (p t)*(1+t*F u p t))=
    (mult D (p t)*mult D (q t))*((1+t*F v q t)*(1+t*F u p t)) by ring,cross,one_mul]
  dsimp only [Pi.mul_apply,Pi.add_apply,Function.comp_apply,F]
  field_simp [ne']
  ring

end EoS.R4.Branch

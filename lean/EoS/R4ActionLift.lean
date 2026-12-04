module

public import EoS.R4ActionVariable
public import EoS.R4ActionMovingStatement
public import EoS.R4ScaledCalculus
@[expose] public section
noncomputable section
namespace EoS.R4

open EoS.R3.Action Set Filter
open Action (Jet2)
open scoped ContDiff Topology

/-- Two local pieces suffice for the logarithmic action law: the derivatives of
the original pair map and the first derivative of the moving smooth correction. -/
theorem pair_action_of_jets (raw : RawPairJets) (moving : MovingStatement) : PairActionJet := by
  intro D
  obtain ⟨U,sU,move⟩ := moving D
  refine ⟨U,sU,?_⟩
  intro p hp
  let z := p.1
  let x := p.2.1
  let u := p.2.2
  let a := slope D z
  let b := beta D z
  let v := speed D z
  let f := b-x^2/2
  let q : CircleState := (b,Real.log x,u)
  let lam := rr D.s z
  let h := rr D.h z
  let C := 3*D.φ (0,z)
  let d := 4*D.ψ (0,z)
  let c := d-C^2
  let w := v*deriv (beta D) z
  let κ := kappa D z
  let P (t : ℝ) := pairStep D t p
  let J := a^2*f+(lam-a^2)*u^2+2*c*x^2-a*C*x*u
  let V := -(2*h+(lam+a^2)*x^2)*u-a*C*x^3
  have P₀ : P 0=p := pair_zero .. 
  have nz : x ≠ 0 := hp.2
  have hb : 0 < b := hp.1
  have same : drive b (Real.log x) = f := by rw [drive,Action.exp_log_sq nz]
  obtain ⟨Z,_,L,N⟩ := raw D p nz
  change Jet2 (fun t => (P t).1) z 0 (4*v) at Z
  change Jet2 (fun t => Real.log (P t).2.1) (Real.log x) (2*a*u) (2*J) at L
  change Jet2 (fun t => (P t).2.2) u (2*a*f) (2*V) at N
  have A := Z.stationary (slope_smooth D)
  have B := Z.stationary (beta_smooth D)
  have F := Action.variable_area_jet B hb L N (by rw [same]; ring)
  have E := A.mul F
  have cc := move p hp
  have pairSmooth : ContDiff ℝ ∞ P := by
    have st := (scaled_smooth D).comp (contDiff_id.prodMk (contDiff_const (c:=p)))
    exact (scaled_smooth D).comp (contDiff_id.prodMk st)
  have sm : ContDiffAt ℝ ∞ (fun t => U (P t)) 0 := (sU.contDiffAt
    ((omega_open D).mem_nhds (P₀ ▸ hp))).comp 0 pairSmooth.contDiffAt
  obtain ⟨_,X⟩ := Jet2.of_smooth sm cc
  let T := Jet2.time
  let full := ((E.add (T.mul X)).sub ((Jet2.const (frozen D p)).add (T.mul (Jet2.const (U p))))).sub
    (((T.sq.mul (Jet2.const 2)).mul (Jet2.const κ)).mul (Jet2.const (frozen D p)))
  have cap : κ = Action.rate a lam h c b + v*deriv (slope D) z/a := by
    dsimp [κ,Action.rate,a,b,c,d,C,lam,h,v,kappa,beta]
    field_simp [(slope_pos D z).ne']
    ring
  have f₀ : frozen D p=a*phaseArea q := rfl
  change Jet2 (fun t => frozen D (P t) + t*U (P t) - (frozen D p + t*U p) -
    2*t^2*κ*frozen D p) 0 0 0
  convert full using 1
  · funext t
    change _ - 2*t^2*κ*frozen D p = _ - t^2*2*κ*frozen D p
    rw [mul_comm (2:ℝ) (t^2)]
    rfl
  all_goals simp only [P₀,f₀,zero_mul,mul_zero,zero_add,add_zero,sub_self,one_mul,mul_one,one_pow,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
  all_goals try solve | dsimp only [a,b,q]; ring
  rw [cap]
  dsimp only [Action.source,Action.rate,J,V,q,f,c,w,lam,h,C,d,u,x,z,v,b,a,phaseArea] 
  have e2 := Action.exp_log_sq (a:=p.2.1) hp.2
  simp only [drive,e2]
  field_simp [(slope_pos D p.1).ne']
  ring

end EoS.R4

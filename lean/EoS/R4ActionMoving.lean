module

public import EoS.R4ActionMovingStatement
public import EoS.R4Raw
public import EoS.R4ActionAreaJets

@[expose] public section
noncomputable section
namespace EoS.R4
open EoS.R3.Action Set Filter Topology
open scoped ContDiff

theorem moving_corrector : MovingStatement := by
  intro D
  obtain ⟨G,sG,dG⟩ := confinement_homological
  obtain ⟨_,sH,_,sC,diff⟩ := physical_differentials
  let q (p : Phase) : CircleState := (beta D p.1,Real.log p.2.1,p.2.2)
  let c (z : ℝ) := 4*D.ψ (0,z)-9*(D.φ (0,z))^2
  let C (z : ℝ) := 3*D.φ (0,z)
  let w (z : ℝ) := speed D z*deriv (beta D) z
  let R (z : ℝ) := Action.primitiveArea G (slope D z) (rr D.s z) (rr D.h z) (c z) (w z)
  let U (p : Phase) := R p.1 (q p) -
    slope D p.1*Hphase (q p)*(beta D p.1-p.2.1^2/2)*C p.1*p.2.1/2
  have sq : ContDiffOn ℝ ∞ q (omega D) := by
    unfold q; fun_prop (disch := intro p hp; exact hp.2)
  have maps : MapsTo q (omega D) positiveCylinder := fun _ hp => hp.1
  have hH := sH.comp sq maps
  have hC := sC.comp sq maps
  have hG := sG.comp sq maps
  have sr {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rr f) := by
    rw [funext (rr_pr hf)]
    exact (pr_smooth (pr_smooth hf)).comp (contDiff_const.prodMk contDiff_id)
  have slap := sr D.smoothS
  have sh := sr D.smoothH
  have sc : ContDiff ℝ ∞ c := by have H := D.smoothPhi; have P := D.smoothPsi; unfold c; fun_prop
  have sCC : ContDiff ℝ ∞ C := by have H := D.smoothPhi; unfold C; fun_prop
  have sw : ContDiff ℝ ∞ w := (speed_smooth D).mul ((contDiff_infty_iff_deriv.mp (beta_smooth D)).2)
  have hgq : ContDiffOn ℝ ∞ (fun p => G (q p)) (omega D) := hG
  have hcq : ContDiffOn ℝ ∞ (fun p => Cphase (q p)) (omega D) := hC
  have hhq : ContDiffOn ℝ ∞ (fun p => Hphase (q p)) (omega D) := hH
  have co {g : ℝ → ℝ} (s : ContDiff ℝ ∞ g) :
      ContDiffOn ℝ ∞ (fun p : Phase => g p.1) (omega D) := (s.comp contDiff_fst).contDiffOn
  have hcφ := co sCC
  have hc' := co sc
  have hw := co sw
  have hsl := co slap
  have hh := co sh
  have ha := co (slope_smooth D)
  have hb := co (beta_smooth D)
  have sU : ContDiffOn ℝ ∞ U (omega D) := by
    unfold U R Action.primitiveArea Action.primitive Action.rate drive
    dsimp only
    apply ContDiffOn.sub
    · apply ContDiffOn.sub
      · apply ContDiffOn.add
        · exact hw.mul hcq
        · apply ContDiffOn.mul _ hgq
          fun_prop
      · apply ContDiffOn.mul hhq
        fun_prop
    · fun_prop
  refine ⟨U,sU,?_⟩
  intro p hp
  let z := p.1
  let x := p.2.1
  let u := p.2.2
  let a := slope D z
  let b := beta D z
  let f := b-x^2/2
  let P (t : ℝ) := pairStep D t p
  let F (t : ℝ) : Phase := (z,(P t).2)
  let W (t : ℝ) := q (F t)
  have p0 : P 0=p := pair_zero D p
  have f0 : F 0=p := by simp [F,p0,z]
  have w0 : W 0=q p := by simp [W,f0]
  have fd : drive b (Real.log x)=f := by
    unfold drive f
    rw [Action.exp_log_sq hp.2]
  obtain ⟨zj,xj,lj,uj⟩ := raw_pair_jets D p hp.2
  have pairVelocity : HasDerivAt P (0,2*a*x*u,2*a*f) 0 :=
    zj.first.prodMk (xj.prodMk uj.first)
  have fixedVelocity : HasDerivAt F (0,2*a*x*u,2*a*f) 0 :=
    (hasDerivAt_const _ _).prodMk (xj.prodMk uj.first)
  have qvelocity : HasDerivAt W ((2*a) • phaseField (q p)) 0 := by
    convert (hasDerivAt_const (0:ℝ) b).prodMk (lj.first.prodMk uj.first) using 1
    change ((2*a) • ((0,u,drive b (Real.log x)):CircleState)) = (0,2*a*u,2*a*f)
    rw [fd]
    ext <;> simp
  have qp : q p ∈ positiveCylinder := maps hp
  have pulled {L : CircleState → ℝ} (hL : Taylor.Smooth L) :
      HasDerivAt (fun t => L (W t)) ((2*a)*fderiv ℝ L (q p) (phaseField (q p))) 0 := by
    have d := ((hL.contDiffAt (cylinder_open.mem_nhds qp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 qvelocity w0.symm
    simpa only [map_smul,smul_eq_mul,Function.comp_def] using d
  obtain ⟨sR,dR⟩ := Action.primitive_area_rate G sG dG a (rr D.s z) (rr D.h z) (c z) (w z)
  have dr := pulled sR
  have dh := pulled sH
  rw [(diff _ qp).2.1,mul_zero] at dh
  have derx : HasDerivAt (fun t => (P t).2.1) (2*a*x*u) 0 := xj
  have dx2 := (hasDerivAt_const (0:ℝ) b).sub ((derx.pow 2).div_const 2)
  have dharm := (((((dh.const_mul a).mul dx2).mul_const (C z)).mul derx).div_const 2)
  have dfixed := dr.sub dharm
  have fullD := ((sU.contDiffAt ((omega_open D).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have d1 := fullD.comp_hasDerivAt_of_eq 0 pairVelocity p0.symm
  have d2 := fullD.comp_hasDerivAt_of_eq 0 fixedVelocity f0.symm
  have deq := d2.unique dfixed
  rw [deq] at d1
  convert d1 using 1
  · rfl
  have eqn := dR (q p) qp
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,W,w0,p0,
    f0] at *
  change _ = _*((fderiv ℝ (R z) (q p)) (phaseField (q p))) - _
  change (fderiv ℝ (R z) (q p)) (phaseField (q p)) + _ + _ = _ at eqn
  dsimp only [q,z,x,u,a,b,f,C,c,w,R] at *
  linear_combination -(2*slope D p.1)*eqn

end EoS.R4

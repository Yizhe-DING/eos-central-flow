module

public import EoS.R3QuarticStatement
public import EoS.R3PhaseStep

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open Set
open scoped ContDiff

theorem quartic_step (ψ ε : ℝ) (p : EoS.Sliding.Point) :
    quarticGD ψ ε p = ⟨-(1+p.r+p.r^2+4*ψ*p.x^2)*p.x,
      p.r+ε*(1+p.z)-(1+2*p.r)*p.x^2/2,p.z+ε*(1+p.r)⟩ := by
  obtain ⟨x,r,z⟩ := p
  have old := Sliding.step_eq ε ⟨x,r,z⟩
  have X := congrArg Sliding.Point.x old
  have R := congrArg Sliding.Point.r old
  have Z := congrArg Sliding.Point.z old
  unfold Sliding.step at X R Z
  dsimp only at X R Z
  have hx : DifferentiableAt ℝ (fun y => Sliding.loss ε y r z) x := by unfold Sliding.loss; fun_prop
  have add := deriv_add hx (show DifferentiableAt ℝ (fun y : ℝ => ψ*y^4) x by fun_prop)
  have quart := ((((hasDerivAt_id x).pow 4).const_mul ψ)).deriv
  unfold quarticGD quarticLoss
  dsimp only
  congr 1
  · rw [show deriv (fun v => Sliding.loss ε v r z+ψ*v^4) x =
      deriv (fun v => Sliding.loss ε v r z) x+deriv (fun v => ψ*v^4) x by exact add]
    change deriv (fun v => ψ*v^4) x = _ at quart
    rw [quart]
    dsimp; nlinarith only [X]
  · simpa only [deriv_add_const] using R
  · simpa only [deriv_add_const] using Z

theorem quartic_phase_step {ψ t : ℝ} (hψ : 0 ≤ ψ) (ht : 0 < t)
    (p : Sliding.Point) (hn : p.x ≠ 0) :
    let n := quarticGD ψ (t^2) p
    let l := phaseL t p
    let u := phaseU t p
    let b := phaseB p
    n.x ≠ 0 ∧ phaseB n = b+t^2*(1+t*u) ∧ phaseL t n = quarticFastL ψ t l u ∧
      phaseU t n = fastP 0 b t l u := by
  intro n l u b
  have r : t*u=p.r := by dsimp [u,phaseU]; field_simp
  have xx := phase_square p ht hn
  change p.x^2=t^2*Real.exp (2*l) at xx
  have pos : 0 < 1+p.r+p.r^2+4*ψ*p.x^2 := by
    nlinarith only [sq_nonneg (p.r+1/2), mul_nonneg hψ (sq_nonneg p.x)]
  dsimp only [n]
  rw [quartic_step]
  dsimp only [phaseB,phaseL,phaseU]
  refine ⟨mul_ne_zero (neg_ne_zero.mpr pos.ne') hn,?_,?_,?_⟩
  · rw [r]; dsimp [b,phaseB]; ring
  · change Real.log (|-(1+p.r+p.r^2+4*ψ*p.x^2)*p.x|/t) = l+Real.log _
    rw [abs_mul,abs_neg,abs_of_pos pos, mul_div_assoc,Real.log_mul pos.ne' (div_pos (abs_pos.mpr hn) ht).ne']
    change Real.log _+l = _
    rw [r,xx]
    ring_nf
  · unfold fastP
    rw [← r,xx]
    dsimp only [b,phaseB]
    field_simp
    ring

end EoS.R3.Action

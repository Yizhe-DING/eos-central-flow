module
public import EoS.R5ConeMetricCoordinates

/-! Compare the two-step oscillator polynomial evaluated at the moving
normal coordinates with the jets of the actual sharpness variables.
Next use compact Taylor bounds to transfer the physical endpoint. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric.Coordinates
open R3.Action R4.Action ConeAction.Pair
open scoped ContDiff

/-- Remove the oscillatory normal displacement to first order. The input
momentum in p is (s−2)/δ, and the output is normalized by the local slope. -/
def normalize (t beta : ℝ) (p : State) : State :=
  let a := p .slope
  let u := p .momentum/a
  let lam := p .sharpHess
  fun i => match i with
    | .slope => a-t*u*lam
    | .confinement => p .confinement-t*u*beta
    | .momentum => u+t*lam*u^2/(2*a)
    | i => p i

/-- In raw variables, the slope and the confinement each move by their
center-flow derivative plus the normal derivative times the fast forcing.
After normalization all four pair jets agree with the oscillator endpoint.
The last hypothesis is the covariant Hessian identity `normal_coefficients`. -/
theorem endpoint_jets (p : State) (beta : ℝ) (ha : 0 < p .slope)
    (balance : p .sharpHess*p .confinement + p .slope*beta - p .slopeSpeed / p .slope = -p .tiltHess) :
    let a := p .slope
    let b := p .confinement
    let l := p .logAmp
    let u := p .momentum/a
    let lam := p .sharpHess
    let f := drive b l
    let Q := Real.exp (2*l)
    let q := fun t => endpoint t (normalize t beta p)
    Jet2 (fun t => q t .slope) a (-u*lam) (4*p .slopeSpeed) ∧
    Jet2 (fun t => q t .confinement) b (-u*beta) (4*p .confSpeed) ∧
    Jet2 (fun t => q t .logAmp) l (2*a*u)
      (2*(a^2*f-a^2*u^2+2*p .cubic*Q+2*p .transverse)) ∧
    Jet2 (fun t => q t .momentum) u (2*a*f+lam*u^2/(2*a))
      (-2*a^2*Q*u-4*u*p .slopeSpeed/a) := by
  intro a b l u lam f Q q
  let A (t : ℝ) := a-t*u*lam
  let B (t : ℝ) := b-t*u*beta
  let U (t : ℝ) := u+t*lam*u^2/(2*a)
  have hA : Jet2 A a (-(u*lam)) 0 := by
    convert (Jet2.const a).sub ((Jet2.time.mul (Jet2.const u)).mul (Jet2.const lam)) using 1 <;> first | rfl | ring
  have hB : Jet2 B b (-(u*beta)) 0 := by
    convert (Jet2.const b).sub ((Jet2.time.mul (Jet2.const u)).mul (Jet2.const beta)) using 1 <;> first | rfl | ring
  have hU : Jet2 U u (lam*u^2/(2*a)) 0 := by
    convert (Jet2.const u).add (Jet2.time.mul (Jet2.const (lam*u^2/(2*a)))) using 1 <;> first | funext t; dsimp [U]; ring | ring
  have df : HasDerivAt (fun t => drive (B t) l) (-(u*beta)) 0 := hB.first.sub_const _
  have A0 := hA.val0
  have B0 := hB.val0
  have U0 := hU.val0
  have as' : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have bs' : ContDiff ℝ ∞ B := by unfold B; fun_prop
  have us' : ContDiff ℝ ∞ U := by unfold U; fun_prop
  have ka := increment hA contDiffAt_const (contDiffAt_const (c:=2*p .slopeSpeed)) (hasDerivAt_const (0:ℝ) (0:ℝ))
  have kb := increment hB contDiffAt_const (contDiffAt_const (c:=2*p .confSpeed)) (hasDerivAt_const (0:ℝ) (0:ℝ))
  let v (t : ℝ) := 2*A t*U t
  let k (t : ℝ) := (A t)^2*drive (B t) l + (lam-(A t)^2)*(U t)^2+2*p .cubic*Q+2*p .transverse
  have kl := increment (Jet2.const l) (v:=v) (k:=k) (by unfold v; fun_prop)
    (by unfold k drive; fun_prop) ((hA.first.const_mul 2).mul hU.first)
  let vv (t : ℝ) := 2*A t*drive (B t) l
  let kk (t : ℝ) := -(2*p .tiltHess+(lam+(A t)^2)*Q)*(U t)
  have ku := increment hU (v:=vv) (k:=kk) (by unfold vv drive; fun_prop) (by unfold kk; fun_prop)
    ((hA.first.const_mul 2).mul df)
  refine ⟨?_,?_,?_,?_⟩
  · convert ka using 1 <;> first | rfl | ring
  · convert kb using 1 <;> first | rfl | ring
  · convert kl using 1
    · rfl
    · simp [v,A0,U0]
    · dsimp only [v,k]; rw [A0,B0,U0]; dsimp only [f]; field_simp [show a ≠ 0 from ha.ne']; ring
  · convert ku using 1
    · rfl
    · dsimp only [vv]; rw [A0,B0]; ring
    · dsimp only [vv,kk]; rw [A0,B0,U0]; change lam*b+a*beta-p .slopeSpeed/a = -p .tiltHess at balance
      dsimp only [drive,Q]
      field_simp [show a ≠ 0 from ha.ne'] at balance ⊢
      linear_combination 4*u*balance

#print axioms endpoint_jets
end EoS.R5.ConeMetric.Coordinates

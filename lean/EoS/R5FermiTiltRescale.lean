module
public import EoS.R5FermiCoreOrbit
public import EoS.R5ConeAction

/-! R5-04. Target: restart the frozen bounded-depth physical laws on a
compact phase box with arbitrary upper amplitude, by rescaling the tilt
and slow clock. Progress: identify the exact GD and oscillator scalings.
Next: apply the frozen estimates with the enlarged entry unit. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.Rescale
open Flat (Vec Pt)
open Filter Set
open scoped ContDiff Topology InnerProductSpace
variable {m q d n : ℕ}

def flat (F : Flat.Data m q) (a : ℝ) : Flat.Data m q :=
  { F with h := a • F.h, smoothH := F.smoothH.const_smul a }

/-- Multiply both descriptions of the tilt by the same real constant. -/
def physical (D : Data m q d) (a : ℝ) : Data m q d where
  flat := flat D.flat a
  metric := D.metric
  gamma := D.gamma
  frame := D.frame
  gamma_smooth := D.gamma_smooth
  frame_smooth := D.frame_smooth
  orthogonal := D.orthogonal
  induced := D.induced
  chart := D.chart
  radius := D.radius
  radius_pos := D.radius_pos
  source_eq := D.source_eq
  chart_eq := D.chart_eq
  inverse_smooth := D.inverse_smooth
  g := D.g
  h := a • D.h
  g_smooth := D.g_smooth
  h_smooth := D.h_smooth.const_smul a
  pull_g := D.pull_g
  pull_h p hp := congrArg (fun z : ℝ => a*z) (D.pull_h p hp)

theorem gd_eq (D : Data m q d) (a ε : ℝ) : gd (physical D a) ε = gd D (a*ε) := by
  funext z
  unfold gd
  have eqn : (fun t => (physical D a).g t + ε*(physical D a).h t) =
      fun t => D.g t + (a*ε)*D.h t := by
    funext t
    change D.g t+ε*(a*D.h t)=_
    ring
  rw [eqn]

theorem orbit_eq (D : Data m q d) (a ε : ℝ) (p : Pt m q) (k : ℕ) :
    orbit (physical D a) ε p k = orbit D (a*ε) p k := by
  unfold orbit
  rw [gd_eq]
  rfl

private theorem gradient (f : Vec n → ℝ) (a : ℝ) (y : Vec n) :
    Flat.grad (a • f) y = a • Flat.grad f y := by
  rw [Flat.grad_riesz,Flat.grad_riesz,fderiv_const_smul_field]
  exact ((InnerProductSpace.toDual ℝ _).symm).map_smul _ _

private theorem derivative (f : Vec n → ℝ) (a : ℝ) (y u : Vec n) :
    fderiv ℝ (a • f) y u = a * fderiv ℝ f y u := by
  rw [fderiv_const_smul_field]
  rfl

private theorem potential_metricHess {U : Set (Vec m)} (G : Robust.Metric m U) (f : Vec m → ℝ)
    (a : ℝ) (y u : Vec m) :
    Robust.metricHessDiag G (a • f) y u = a*Robust.metricHessDiag G f y u := by
  unfold Robust.metricHessDiag Flat.hess
  have eqn : (fun z => fderiv ℝ (a • f) z u) = a • fun z => fderiv ℝ f z u :=
    funext (fun z => derivative f a z u)
  rw [eqn,derivative,derivative,mul_sub]

theorem drive (D : Data m q d) (a : ℝ) (y : Vec m) :
    Robust.b (reference (physical D a)) y = a * Robust.b (reference D) y := by
  change -inner ℝ _ (D.metric.gram y ((D.metric.gram y).symm (Flat.grad (a • Flat.hV D.flat) y))) = _
  rw [gradient,map_smul,map_smul,real_inner_smul_right]
  exact (mul_neg a _).symm

theorem variance (D : Data m q d) (a : ℝ) (y : Vec m) :
    Cone.sigma2 (asCone (physical D a)) y = a * Cone.sigma2 (asCone D) y := by
  change 2*Robust.b (reference (physical D a)) y / (Robust.slope (reference D) y)^2 = _
  rw [drive]
  have alg (u v : ℝ) : 2*(a*u)/v = a*(2*u/v) := by ring
  exact alg _ _

theorem field (D : Data m q d) (a : ℝ) (y : Vec m) :
    Robust.flowField (reference (physical D a)) y = a • Robust.flowField (reference D) y := by
  change -(D.metric.gram y).symm (Flat.grad (a • Flat.hV D.flat) y) -
    (Cone.sigma2 (asCone (physical D a)) y/2) • _ = a • (-_ - (Cone.sigma2 (asCone D) y/2) • _)
  rw [gradient,map_smul,variance,smul_sub,smul_neg,smul_smul,mul_div_assoc]
  rfl

theorem rate (D : Data m q d) (a : ℝ) (y : Vec m) :
    Cone.kappa (asCone (physical D a)) y = a * Cone.kappa (asCone D) y := by
  let n := (Robust.slope (reference D) y)⁻¹ • Robust.metricGrad D.metric D.flat.s y
  let f := fun z => Real.log (Robust.slope (reference D) z)
  change Cone.sigma2 (asCone (physical D a)) y * _ - Robust.metricHessDiag D.metric (a • Flat.hV D.flat) y n +
    fderiv ℝ f y (Robust.flowField (reference (physical D a)) y) = _
  rw [variance,potential_metricHess,field,map_smul,smul_eq_mul]
  have alg (b v h g : ℝ) : a*b*v-a*h+a*g=a*(b*v-h+g) := by ring
  exact alg _ _ _ _

theorem amplitude (D : Data m q d) (a ε : ℝ) (p : Pt m q) :
    Flat.amplitude (physical D a).flat ε p = Flat.amplitude D.flat (a*ε) p := by
  let y := p.1
  let h (z : Vec (q+1)) := D.flat.h (y,z)
  change |inner ℝ _ p.2 + ε*inner ℝ _ (Flat.grad (a • h) 0)/D.flat.s y| =
    |inner ℝ _ p.2 + (a*ε)*inner ℝ _ (Flat.grad h 0)/D.flat.s y|
  rw [gradient,real_inner_smul_right]
  rw [← mul_assoc, mul_comm ε a]
  rfl

#print axioms gd_eq
#print axioms rate
#print axioms amplitude
end EoS.R5.FermiCore.Rescale

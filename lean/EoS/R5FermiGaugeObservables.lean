module
public import EoS.R5FermiGaugeTube
public import EoS.R5FermiGaugeJets

/-! R5-04. Target: identify the physical action, drift integrand and
footpoint covariance under a local orthogonal eigenframe. Progress: use the
same ambient step and the invariant reduced normal jets. Next: glue local
action estimates through a finite cover of a compact flow arc. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.Gauge
open Flat (Vec Pt)
open Filter Set
open scoped ContDiff Topology InnerProductSpace
variable {m q d : ℕ} {D : Data m q d}

theorem valley_potential (G : Gauge D.flat) : Flat.hV G.flat = Flat.hV D.flat := by
  funext y
  simp [Flat.hV,flat,coords]

theorem slope_eq (G : Gauge D.flat) :
    Robust.slope (reference G.physical) = Robust.slope (reference D) := rfl

theorem drive_eq (G : Gauge D.flat) :
    Robust.b (reference G.physical) = Robust.b (reference D) := by
  funext y
  unfold Robust.b
  change -Robust.pairing G.metric y _ (Robust.metricGrad G.metric (Flat.hV G.flat) y) = _
  rw [valley_potential G]
  rfl

theorem variance_eq (G : Gauge D.flat) :
    Cone.sigma2 (asCone G.physical) = Cone.sigma2 (asCone D) := by
  funext y
  change 2*Robust.b (reference G.physical) y / (Robust.slope (reference G.physical) y)^2 = _
  rw [drive_eq,slope_eq]
  rfl

theorem flow_field_eq (G : Gauge D.flat) :
    Robust.flowField (reference G.physical) = Robust.flowField (reference D) := by
  funext y
  change -Robust.metricGrad G.metric (Flat.hV G.flat) y -
    (Cone.sigma2 (asCone G.physical) y / 2) • _ = _
  rw [valley_potential,variance_eq]
  rfl

theorem kappa_eq (G : Gauge D.flat) {y : Vec m} (hy : y ∈ G.U) :
    Cone.kappa (asCone G.physical) y = Cone.kappa (asCone D) y := by
  let n := (Robust.slope (reference D) y)⁻¹ • Robust.metricGrad D.metric D.flat.s y
  change Cone.sigma2 (asCone G.physical) y * ((Robust.slope (reference G.physical) y)^2 -
    Robust.metricHessDiag G.metric D.flat.s y n / 2 + 8*Flat.psiEff G.flat y -
    18*(Flat.phi G.flat y)^2) - Robust.metricHessDiag G.metric (Flat.hV G.flat) y n +
    fderiv ℝ (fun z => Real.log (Robust.slope (reference G.physical) z)) y
      (Robust.flowField (reference G.physical) y) = _
  rw [variance_eq,slope_eq,G.psi_eq hy,G.phi_sq_eq hy,valley_potential,flow_field_eq]
  rfl

theorem amplitude_eq (G : Gauge D.flat) {p : Pt m q} (hy : p.1 ∈ G.U) (ε : ℝ) :
    Flat.amplitude G.flat ε p = Flat.amplitude D.flat ε (G.old p) := by
  let y := p.1
  let O := G.O y
  let h (z : Vec (q+1)) := D.flat.h (y,z)
  have sm : ContDiff ℝ ∞ h := D.flat.smoothH.comp (contDiff_const.prodMk contDiff_id)
  have fibre : (fun x => G.flat.h (y,x)) = fun x => h (O x) := by
    funext x
    simp [flat,coords,G.agree hy,h,O,y]
  have grad : O (Flat.grad (fun x => G.flat.h (y,x)) 0) = Flat.grad h 0 := by
    rw [fibre]
    simpa only [map_zero] using grad_isometry O (sm.differentiable (by simp)) 0
  change |inner ℝ (axis q) p.2 + ε * inner ℝ (axis q) (Flat.grad (fun x => G.flat.h (y,x)) 0) / D.flat.s y| =
    |inner ℝ (D.flat.v y) (O p.2) + ε * inner ℝ (D.flat.v y) (Flat.grad h 0) / D.flat.s y|
  rw [← grad]
  rcases G.top y hy with hp|hn
  · rw [hp,O.inner_map_map,O.inner_map_map]
  · rw [hn,inner_neg_left,inner_neg_left,O.inner_map_map,O.inner_map_map]
    simp only [mul_neg,neg_div,← neg_add,abs_neg]


theorem action_eq (G : Gauge D.flat) {p : Pt m q} (hy : p.1∈G.U) (ε : ℝ) :
    Cone.action (asCone G.physical) ε p = Cone.action (asCone D) ε (G.old p) := by
  unfold Cone.action Robust.action
  change R3.Action.area (Robust.b (reference G.physical) p.1) ((Robust.slope (reference G.physical) p.1)^2)
    (_ + R3.Action.V (Robust.b (reference G.physical) p.1) ((Robust.slope (reference G.physical) p.1)^2) (Real.log (Flat.amplitude G.flat ε p / Real.sqrt ε))) = _
  rw [drive_eq,slope_eq,G.amplitude_eq hy]
  rfl

theorem same_orbit (G : Gauge D.flat) (ε : ℝ) (p : Pt m q) (k : ℕ) :
    orbit G.physical ε p k = orbit D ε (G.old p) k := rfl

theorem same_displacement (G : Gauge D.flat) (z : Vec d) :
    displacement G.physical z = displacement D z := rfl

theorem covariance_target (G : Gauge D.flat) {y : Vec m} (hy : y∈G.U) (u w : Vec d) :
    let a := G.physical.frame y (G.physical.flat.v y)
    let b := D.frame y (D.flat.v y)
    Cone.sigma2 (asCone G.physical) y * inner ℝ u a * inner ℝ w a =
      Cone.sigma2 (asCone D) y * inner ℝ u b * inner ℝ w b := by
  dsimp only
  rw [variance_eq]
  change _ * inner ℝ u (D.frame y (G.O y (axis q))) * inner ℝ w (D.frame y (G.O y (axis q))) = _
  rcases G.top y hy with h|h <;> simp [h]

#print axioms kappa_eq
#print axioms amplitude_eq
#print axioms action_eq
#print axioms same_orbit
#print axioms same_displacement
#print axioms covariance_target
end EoS.R5.FermiCore.Gauge

module
public import EoS.R5FermiTiltRescale

/-! R5-04. Target: the affine clock of a restarted physical orbit preserves
the scalar drift integral. Progress: reparameterize the restricted flow
by its true tilted vector field. Next: use fixed reference times in the
finite chart cover, allowing the actual grid entrance to lag by one step. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.Rescale
open Flat (Vec Pt)
open Filter Set
open scoped ContDiff Topology InnerProductSpace
variable {m q d : ℕ}

theorem flow_segment (D : Data m q d) {Y : ℝ → Vec m} {T h a u : ℝ}
    (flow : Cone.Flow (asCone D) T Y) (ha : 0<a) (hu : 0≤u) (endT : u+a*h≤T) :
    Cone.Flow (asCone (physical D a)) h (fun t => Y (u+a*t)) := by
  let f (t : ℝ) := u+a*t
  have maps : MapsTo f (Icc 0 h) (Icc 0 T) := by
    intro t ht
    exact ⟨add_nonneg hu (mul_nonneg ha.le ht.1),
      (add_le_add_right (mul_le_mul_of_nonneg_left ht.2 ha.le) u).trans endT⟩
  intro t ht
  obtain ⟨hy,hs,slope,pos,dy⟩ := flow (f t) (maps ht)
  refine ⟨hy,hs,slope,?_,?_⟩
  · rw [show Robust.sigma2 (Cone.reference (asCone (physical D a))) (Y (f t)) =
      a*Cone.sigma2 (asCone D) (Y (f t)) from variance D a _]
    exact mul_pos ha pos
  · have der : HasDerivAt f a t := by simpa [f] using (((hasDerivAt_id t).const_mul a).const_add u)
    change HasDerivWithinAt (Y ∘ f) (Robust.flowField (reference (physical D a)) (Y (f t))) _ _
    rw [field]
    exact dy.scomp t der.hasDerivWithinAt maps

theorem integral_rate (D : Data m q d) (Y : ℝ → Vec m) (a u s t : ℝ) :
    (∫ x in s..t, Cone.kappa (asCone (physical D a)) (Y (u+a*x))) =
      ∫ x in (u+a*s)..(u+a*t), Cone.kappa (asCone D) (Y x) := by
  let f (x : ℝ) := Cone.kappa (asCone D) (Y (u+x))
  simp only [rate]
  rw [intervalIntegral.integral_const_mul]
  have changeT := intervalIntegral.smul_integral_comp_mul_left (a:=s) (b:=t) f a
  change a * (∫ x in s..t, f (a*x)) = _
  rw [show a * (∫ x in s..t, f (a*x)) = ∫ x in a*s..a*t, f x from changeT]
  exact intervalIntegral.integral_comp_add_left (fun x => Cone.kappa (asCone D) (Y x)) u

#print axioms flow_segment
#print axioms integral_rate
end EoS.R5.FermiCore.Rescale

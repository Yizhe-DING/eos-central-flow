module
public import EoS.R5ConePhysicalCorrected
public import EoS.R5ConeCapContinuation

/- Goal: encode all actual phase-box states in one compact family on
which the metric normalization and corrected area are defined. Progress:
zero-free logarithmic chart and compact image. Next: insert the pair. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric.Fields
open Cone Cone.Critical Confinement R3.Action R4.Action ConeAction.Pair Coordinates
open Flat (Vec Pt)
open Set Filter
open scoped ContDiff Topology
variable {m q : ℕ}

def physicalRaw (D : Cone.Data m q) (δ : ℝ) (z : Pt m q) :=
  raw D z.1 (Real.log (phaseValue D.flat δ z)) (phaseSharp D.flat δ z.1)

/-- The measured logarithm is bounded even when the chosen top eigenvector
changes sign. The compact annulus is imposed on the physical amplitude. -/
theorem box_readout (D : Cone.Data m q) {G : CircleState → ℝ} (sG : Taylor.Smooth G)
    {S : Set (Vec m)} (hs : IsCompact S) (sub : S ⊆ regular D) {A : ℝ} (hA : 1≤A) :
    ∃ C μ : ℝ, 1≤C ∧ 0<μ ∧ ∀ δ (z : Pt m q), 0<δ → δ≤μ → PhaseBox D S A δ z →
      |physicalCorrected D G δ z-action D (δ^2) z|≤C*δ ∧ |Real.log (phaseValue D.flat δ z)|≤C ∧
      |phaseSharp D.flat δ z.1|≤A := by
  obtain ⟨F,hF,fields⟩ := signed_field_bounds D.flat hs (fun y hy => (sub hy).1)
  let H := A+F
  have hH : 1≤H := by dsimp [H]; linarith
  have aH : A≤H := by dsimp [H]; linarith
  have ap : 0<A := by linarith
  obtain ⟨L,μ,hL,hμ,close⟩ := physical_corrected_close D sG hs sub hH
  let V := Set.pi (univ : Set CriticalLog.Slot) (fun _ => Icc (-H) H) ∩
    {v : CriticalLog.Inputs | 1/A≤|v .x|}
  have hv : IsCompact V := (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
    (isClosed_le continuous_const (continuous_apply CriticalLog.Slot.x).abs)
  obtain ⟨J,hJ,chart⟩ := CriticalLog.uniform_log hv (fun v hy => abs_pos.mp ((one_div_pos.mpr ap).trans_le hy.2))
  let U := Icc 0 (1/J) ×ˢ V
  have sc : Continuous (fun z : ℝ × CriticalLog.Inputs => CriticalLog.current z.1 z.2) := by
    unfold CriticalLog.current CriticalLog.quadraticChange; fun_prop
  have slog : ContinuousOn (fun z : ℝ × CriticalLog.Inputs => Real.log (CriticalLog.current z.1 z.2)) U :=
    sc.continuousOn.log (fun z hz => (chart _ _ hz.1.1 hz.1.2 hz.2).1)
  obtain ⟨N,bound⟩ := (isCompact_Icc.prod hv).bddAbove_image slog.abs
  refine ⟨max L N,min 1 (min μ (1/J)),hL.trans (le_max_left ..),by positivity,?_⟩
  intro δ z dp dt box
  obtain ⟨d1,dt⟩ := le_min_iff.mp dt
  obtain ⟨dμ,dJ⟩ := le_min_iff.mp dt
  let x := phaseAmplitude D.flat δ z
  let u := phaseSharp D.flat δ z.1
  let φ := -3*Flat.phi D.flat z.1
  have f := (fields z.1 box.1).2
  have ub : |u|≤A := by rw [show u=(D.flat.s z.1-2)/δ from rfl,abs_div,abs_of_pos dp]; exact (div_le_iff₀ dp).mpr box.2.2.1
  have vnorm : |inner ℝ (D.flat.v z.1) z.2| ≤ A*δ := (abs_real_inner_le_norm ..).trans
    (by simpa [D.flat.unit z.1 (sub box.1).1] using box.2.1)
  have xb : |x|≤H := by
    apply (abs_sub ..).trans
    rw [abs_div,abs_of_pos dp,abs_mul,abs_of_pos dp]
    exact add_le_add ((div_le_iff₀ dp).mpr vnorm) (by simpa using mul_le_mul d1 f.2 (abs_nonneg _) zero_le_one)
  have lo : 1/A≤|x| := (physical_amplitude D.flat dp z).symm ▸ box.2.2.2
  let v : CriticalLog.Inputs := fun i => match i with
    | .x => x | .sharp => u | .quadratic => φ | _ => 0
  have mem : v∈V := by
    refine ⟨?_,lo⟩
    intro i _
    apply abs_le.mp
    cases i <;> first | exact xb | exact ub.trans aH | exact f.1.trans (by dsimp [H]; linarith) | simp only [v,abs_zero]; linarith
  have l := bound (mem_image_of_mem _ (show (δ,v)∈U from ⟨⟨dp.le,dJ⟩,mem⟩))
  have est := close δ z dp dμ box.1 ((one_div_le_one_div_of_le ap aH).trans lo) xb (ub.trans aH)
  exact ⟨est.trans (mul_le_mul_of_nonneg_right (le_max_left ..) dp.le),l.trans (le_max_right ..),ub⟩

/-- An orbit prefix in a physical box uses one compact family of raw states
and metric derivatives. The balance identity holds throughout that family. -/
theorem packed_box (D : Cone.Data m q) {S : Set (Vec m)} (hs : IsCompact S) (sub : S ⊆ regular D)
    {C A : ℝ} : ∃ K : Set (State × ℝ), IsCompact K ∧
    (∀ x∈K, 0<x.1 .slope ∧ 0<x.1 .confinement ∧
      x.1 .sharpHess*x.1 .confinement+x.1 .slope*x.2-x.1 .slopeSpeed/x.1 .slope = -x.1 .tiltHess) ∧
    ∀ δ (z : Pt m q), z.1∈S → |Real.log (phaseValue D.flat δ z)|≤C → |phaseSharp D.flat δ z.1|≤A →
      (physicalRaw D δ z,beta D z.1)∈K := by
  let V := S ×ˢ (Icc (-C) C ×ˢ Icc (-A) A)
  let f (z : Vec m × ℝ × ℝ) := (raw D z.1 z.2.1 z.2.2,beta D z.1)
  have s (z : Vec m × ℝ × ℝ) (hz : z∈V) : ContinuousAt f z := by
    obtain ⟨sr,sb⟩ := slow_smooth D (sub hz.1) z.2.1 z.2.2
    apply ContinuousAt.prodMk _ (sb.continuousAt.comp continuousAt_fst)
    apply continuousAt_pi.mpr
    intro i
    have e := (contDiffAt_pi.mp sr i).continuousAt.comp (continuousAt_fst (p:=z))
    cases i <;> first | exact e | exact continuousAt_fst.comp continuousAt_snd | exact continuousAt_snd.comp continuousAt_snd
  refine ⟨f '' V,(hs.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn (fun z hz => (s z hz).continuousWithinAt),?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    have r := sub hz.1
    refine ⟨r.2.2,?_,?_⟩
    · change 0<(2*Robust.b (reference D) z.1/(a D z.1)^2)/2
      have := r.2.1
      have : 0<a D z.1 := r.2.2
      positivity
    · change _ = -(-(lam D z.1*b D z.1+a D z.1*beta D z.1-adot D z.1/a D z.1))
      rw [neg_neg]; rfl
  · intro δ z yy lb ub
    exact ⟨(z.1,_,_),⟨yy,abs_le.mp lb,abs_le.mp ub⟩,rfl⟩

#print axioms box_readout
#print axioms packed_box
end EoS.R5.ConeMetric.Fields

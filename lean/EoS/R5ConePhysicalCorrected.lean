module
public import EoS.R5ConeDriftFields
public import EoS.R5ConeMetricEndpoint
public import EoS.R5ConePairTransfer
public import EoS.R5ConeRoughStep

/- Goal: compare the corrected oscillator area on the measured trajectory
with the original frozen physical action. Progress: a smooth parameter
homotopy on compact nonzero-amplitude sets. Next: use the pair iteration. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric.Fields
open R3.Action R4.Action ConeAction.Pair Coordinates
open Flat (Vec Pt)
open Cone Cone.Critical
open CriticalLog (changed quadraticChange)
open Set Filter Metric
open scoped ContDiff Topology
variable {m q : ℕ}

def physicalCorrected (D : Cone.Data m q) (G : CircleState → ℝ) (δ : ℝ) (z : Pt m q) :=
  corrected G δ (Coordinates.normalize δ (beta D z.1)
    (raw D z.1 (Real.log (phaseValue D.flat δ z)) (phaseSharp D.flat δ z.1)))

private theorem compact_germ_step {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : ℝ × P → ℝ} {S : Set P} (hs : IsCompact S)
    (sm : ∀ p ∈ S, ContDiffAt ℝ ∞ F (0,p)) :
    ∃ C μ : ℝ, 1 ≤ C ∧ 0 < μ ∧ ∀ t p, 0 ≤ t → t ≤ μ → p ∈ S → |F (t,p)-F (0,p)| ≤ C*t := by
  let R (U : Set P) := ∃ C μ : ℝ, 1 ≤ C ∧ 0 < μ ∧ ∀ t p, 0 ≤ t → t ≤ μ → p ∈ U →
    |F (t,p)-F (0,p)| ≤ C*t
  change R S
  refine hs.induction_on (p:=R) ?_ ?_ ?_ ?_
  · exact ⟨1,1,le_rfl,one_pos,fun _ _ _ _ h => False.elim h⟩
  · rintro U V incl ⟨C,r,hC,hr,H⟩
    exact ⟨C,r,hC,hr,fun t p ht hr hp => H t p ht hr (incl hp)⟩
  · rintro U V ⟨C,r,hC,hr,H⟩ ⟨J,s,hJ,hs',G⟩
    refine ⟨max C J,min r s,hC.trans (le_max_left ..),lt_min hr hs',?_⟩
    intro t p ht hsmall hp
    rcases hp with hp|hp
    · exact (H t p ht (le_min_iff.mp hsmall).1 hp).trans (mul_le_mul_of_nonneg_right (le_max_left ..) ht)
    · exact (G t p ht (le_min_iff.mp hsmall).2 hp).trans (mul_le_mul_of_nonneg_right (le_max_right ..) ht)
  · intro p hp
    obtain ⟨L,V,hV,v⟩ := ((sm p hp).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
    rw [nhds_prod_eq] at hV
    obtain ⟨T,ht,W,hw,inside⟩ := mem_prod_iff.mp hV
    obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp ht
    refine ⟨W,mem_nhdsWithin_of_mem_nhds hw,max 1 L,r/2,le_max_left ..,by positivity,?_⟩
    intro t q tn ts hq
    have lt : t<r := ts.trans_lt (half_lt_self hr)
    have tT : t ∈ T := b (by simpa [mem_ball,Real.dist_eq,abs_of_nonneg tn] using lt)
    have step := v.norm_sub_le (inside (a:=(t,q)) ⟨tT,hq⟩) (inside (a:=(0,q)) ⟨mem_of_mem_nhds ht,hq⟩)
    simpa [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg tn,max_eq_left tn] using
      step.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (L:ℝ)) (norm_nonneg _))

private abbrev Inputs (m : ℕ) := Vec m × (Fin 3 → ℝ)

private def view (D : Cone.Data m q) (z : ℝ × Inputs m) :=
  let t := z.1
  let arg := z.2.2
  let l := Real.log (changed t (quadraticChange t (arg 1) (arg 2)) (arg 0))
  Coordinates.normalize t (beta D z.2.1) (raw D z.2.1 l (arg 1))

private theorem view_reg (D : Cone.Data m q) (p : Inputs m) (hy : p.1∈Confinement.regular D)
    (hx : p.2 0 ≠ 0) : ContDiffAt ℝ ∞ (view D) (0,p) := by
  let c : ℝ × Inputs m := (0,p)
  let t (z : ℝ × Inputs m) := z.1
  let y (z : ℝ × Inputs m) := z.2.1
  let l (z : ℝ × Inputs m) := Real.log (changed z.1 (quadraticChange z.1 (z.2.2 1) (z.2.2 2)) (z.2.2 0))
  let P (z : ℝ × Inputs m) := z.2.2 1
  let b (z : ℝ × Inputs m) := raw D (y z) (l z) (P z)
  have yt : ContDiffAt ℝ ∞ y c := contDiffAt_snd.fst
  have tt : ContDiffAt ℝ ∞ t c := contDiffAt_fst
  have pt : ContDiffAt ℝ ∞ P c := by dsimp [P]; fun_prop
  have lt : ContDiffAt ℝ ∞ l c := by
    apply ContDiffAt.log
    · dsimp [changed,quadraticChange]; fun_prop
    · simpa [c,changed] using hx
  obtain ⟨sc,sb⟩ := slow_smooth D hy 0 0
  have bt : ContDiffAt ℝ ∞ b c := by
    apply contDiffAt_pi.mpr
    intro i
    have coeff (i : Slot) := ((contDiffAt_pi.mp sc) i).comp c yt
    cases i <;> first | exact lt | exact pt | exact coeff .slope | exact coeff .confinement |
      exact coeff .sharpHess | exact coeff .tiltHess | exact coeff .cubic | exact coeff .transverse |
      exact coeff .confSpeed | exact coeff .slopeSpeed
  have ev (i : Slot) := (contDiffAt_pi.mp bt) i
  have ap : 0 < b c .slope := hy.2.2
  have ut := (ev .momentum).div (ev .slope) ap.ne'
  have st := sb.comp c yt
  apply contDiffAt_pi.mpr
  intro i
  cases i <;> first | exact ev .logAmp | exact ev .sharpHess | exact ev .tiltHess | exact ev .cubic |
    exact ev .transverse | exact ev .confSpeed | exact ev .slopeSpeed | exact (ev .slope).sub ((tt.mul ut).mul (ev .sharpHess)) |
    exact (ev .confinement).sub ((tt.mul ut).mul st) |
    exact ut.add (((tt.mul (ev .sharpHess)).mul (ut.pow 2)).div (contDiffAt_const.mul (ev .slope))
      (mul_ne_zero (by norm_num : (2:ℝ)≠0) ap.ne'))

private theorem corrected_view (D : Cone.Data m q) {G : CircleState → ℝ} (sG : Taylor.Smooth G)
    (p : Inputs m) (hy : p.1 ∈ Confinement.regular D) (hx : p.2 0 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Inputs m => corrected G z.1 (view D z)) (0,p) := by
  let c : ℝ × Inputs m := (0,p)
  have sp := view_reg D p hy hx
  have ev (i : Slot) := (contDiffAt_pi.mp sp) i
  have sv : ContDiffAt ℝ ∞ (fun z => phase (view D z)) c :=
    (ev .confinement).prodMk ((ev .logAmp).prodMk (ev .momentum))
  have bpos : 0 < Fields.b D p.1 := by
    change 0<2*Robust.b (reference D) p.1/(Robust.slope (reference D) p.1)^2/2
    have := hy.2.1
    have := hy.2.2
    positivity
  have pos : phase (view D c) ∈ positiveCylinder := by
    change 0<(view D c) .confinement
    simpa [view,c,Coordinates.normalize,raw] using bpos
  have ac := (physical_differentials.1.contDiffAt (cylinder_open.mem_nhds pos)).comp c sv
  let K : Set (State × CircleState) := Prod.snd ⁻¹' positiveCylinder
  have ch : ContDiffOn ℝ ∞ (fun z : State × CircleState => chi G z.1 z.2) K :=
    chi_smooth sG contDiffOn_fst contDiffOn_snd (fun _ hz => hz)
  have corr := (ch.contDiffAt ((cylinder_open.preimage continuous_snd).mem_nhds
    (show (view D c,phase (view D c)) ∈ K from pos))).comp c (sp.prodMk sv)
  exact ((ev .slope).mul ac).add (contDiffAt_fst.mul corr)

/-- On a bounded physical phase box the oscillator corrector, the chart
normalization, and the change of log coordinates alter the actual action
by only O(δ). The bound is uniform through the oscillator center. -/
theorem physical_corrected_close (D : Cone.Data m q) {G : CircleState → ℝ} (sG : Taylor.Smooth G)
    {S : Set (Vec m)} (hs : IsCompact S) (sub : S ⊆ Confinement.regular D)
    {H : ℝ} (hH : 1 ≤ H) :
    ∃ C μ : ℝ, 1 ≤ C ∧ 0 < μ ∧ ∀ δ (z : Pt m q), 0<δ → δ≤μ → z.1∈S →
      1/H ≤ |phaseAmplitude D.flat δ z| → |phaseAmplitude D.flat δ z| ≤ H → |phaseSharp D.flat δ z.1| ≤ H →
      |physicalCorrected D G δ z-action D (δ^2) z| ≤ C*δ := by
  obtain ⟨J,hJ,fields⟩ := signed_field_bounds D.flat hs (fun y hy => (sub hy).1)
  let M := max H J
  let V := Set.pi (univ : Set (Fin 3)) (fun _ => Icc (-M) M) ∩ {v | 1/H ≤ |v 0|}
  have hv : IsCompact V := (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
    (isClosed_le continuous_const (continuous_apply (0:Fin 3)).abs)
  let S' := S ×ˢ V
  have sm (p : Inputs m) (hp : p∈S') := corrected_view D sG p (sub hp.1)
    (abs_pos.mp ((one_div_pos.mpr (by linarith : 0<H)).trans_le hp.2.2))
  obtain ⟨C,μ,hC,hμ,law⟩ := compact_germ_step (hs.prod hv) sm
  refine ⟨C,μ,hC,hμ,?_⟩
  intro δ z dp dt hy lo xb ub
  let x := phaseAmplitude D.flat δ z
  let P := phaseSharp D.flat δ z.1
  let A := -3*Flat.phi D.flat z.1
  let p : Inputs m := (z.1,![x,P,A])
  have mem : p∈S' := by
    refine ⟨hy,?_,lo⟩
    intro i _
    apply abs_le.mp
    fin_cases i
    · exact xb.trans (le_max_left ..)
    · exact ub.trans (le_max_left ..)
    · exact (fields z.1 hy).2.1.trans (le_max_right ..)
  have est := law δ p dp.le dt mem
  change |physicalCorrected D G δ z-corrected G 0 (view D (0,p))| ≤ _ at est
  have e : corrected G 0 (view D (0,p)) =
      a D z.1 * phaseArea (b D z.1,Real.log x,P/a D z.1) := by
    simp [corrected,view,phase,Coordinates.normalize,raw,p,changed]
  rw [e] at est
  have B : 0<sigma2 D z.1 := by
    change 0<2*Robust.b (reference D) z.1/(Robust.slope (reference D) z.1)^2
    have := (sub hy).2.1
    have := (sub hy).2.2
    positivity
  have act := ConeAction.action_scale (reference D) (δ^2) z (sub hy).2.2 B
  rw [Real.sqrt_sq dp.le] at act
  have amp : |x|=Flat.amplitude D.flat (δ^2) z/δ := Confinement.physical_amplitude D.flat dp z
  change action D (δ^2) z = a D z.1 * phaseArea (b D z.1,Real.log (Flat.amplitude D.flat (δ^2) z/δ),P/a D z.1) at act
  rw [act]
  simpa only [←amp,Real.log_abs] using est

#print axioms physical_corrected_close
end EoS.R5.ConeMetric.Fields

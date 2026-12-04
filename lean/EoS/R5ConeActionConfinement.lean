module
public import EoS.R5ConeCovarianceFlow
public import EoS.R5ConeMetricDerivatives
public import EoS.R4Projection

/-! Goal: derive uniform phase confinement for arbitrary positive metric
coefficients along a finite central flow. Progress: action sublevel estimates.
Next: bound initial actions on the same tube. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Confinement
open Flat (Vec Pt)
open Set Filter Metric R3.Action
open scoped ContDiff Topology
variable {m q : ℕ}

def regular (D : Data m q) := {y ∈ D.flat.openSet |
  0 < Robust.b (reference D) y ∧ 0 < Robust.slope (reference D) y}

theorem continuous_fields (D : Data m q) {y : Vec m} (hy : y ∈ D.flat.openSet) :
    ContinuousAt (Robust.b (reference D)) y ∧ ContinuousAt (Robust.slope (reference D)) y := by
  have smh : ContDiff ℝ ∞ (Flat.hV D.flat) := D.flat.smoothH.comp (contDiff_id.prodMk contDiff_const)
  have ss := ConeMetric.smooth_grad D.metric D.flat.isOpen hy
    ((D.flat.smoothS y hy).contDiffAt (D.flat.isOpen.mem_nhds hy))
  have sh := ConeMetric.smooth_grad D.metric D.flat.isOpen hy smh.contDiffAt
  have g := ((D.metric.smooth y hy).contDiffAt (D.flat.isOpen.mem_nhds hy)).continuousAt
  exact ⟨(ss.continuousAt.inner (𝕜:=ℝ) (g.clm_apply sh.continuousAt)).neg,
    (ss.continuousAt.inner (𝕜:=ℝ) (g.clm_apply ss.continuousAt)).sqrt⟩

theorem regular_tube (D : Data m q) {T : ℝ} {Y : ℝ → Vec m} (flow : Flow D T Y) :
    ∃ K : Set (Vec m), IsCompact K ∧ K ⊆ regular D ∧ ∃ r : ℝ, 0<r ∧
      ∀ t ∈ Icc 0 T, ∀ y, ‖y-Y t‖ ≤ r → y ∈ K := by
  have op : IsOpen (regular D) := isOpen_iff_mem_nhds.mpr fun y hy => by
    obtain ⟨cb,ca⟩ := continuous_fields D hy.1
    exact Filter.Eventually.and (D.flat.isOpen.mem_nhds hy.1)
      ((cb.tendsto.eventually_const_lt hy.2.1).and (ca.tendsto.eventually_const_lt hy.2.2))
  let S := Y '' Icc 0 T
  have cY : ContinuousOn Y (Icc 0 T) := fun t ht => (flow t ht).2.2.2.2.continuousWithinAt
  have compact : IsCompact S := isCompact_Icc.image_of_continuousOn cY
  have sub : S ⊆ regular D := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨hy,_,ha,hb,_⟩ := flow t ht
    refine ⟨hy,?_,ha⟩
    change 0<2*Robust.b (reference D) (Y t)/(Robust.slope (reference D) (Y t))^2 at hb
    have := (div_pos_iff_of_pos_right (sq_pos_of_pos ha)).mp hb
    linarith
  obtain ⟨r,hr,inD⟩ := compact.exists_cthickening_subset_open op sub
  exact ⟨cthickening r S,compact.cthickening,inD,r,hr,fun t ht y h =>
    mem_cthickening_of_dist_le y (Y t) r S (mem_image_of_mem _ ht) (by rwa [dist_eq_norm])⟩

def sharpPhase (D : Data m q) (ε : ℝ) (p : Pt m q) := (D.flat.s p.1 - 2)/Real.sqrt ε

def ampPhase (D : Data m q) (ε : ℝ) (p : Pt m q) := Flat.amplitude D.flat ε p/Real.sqrt ε

/-- A bound on the physical action gives both sides of the scaled amplitude
annulus and controls the physical sharpness momentum, uniformly over a
compact regular base set. -/
theorem sublevel_box (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ regular D)
    (Q : ℝ) : ∃ H : ℝ, 1 ≤ H ∧ ∀ ε p, 0<ε → p.1∈K → 0<Flat.amplitude D.flat ε p →
      action D ε p ≤ Q → 1/H ≤ ampPhase D ε p ∧ ampPhase D ε p ≤ H ∧ |sharpPhase D ε p| ≤ H := by
  let b := Robust.b (reference D)
  let d (y : Vec m) := (Robust.slope (reference D) y)^2
  have bpos {y : Vec m} (hy : y∈K) : 0 < b y := (sub hy).2.1
  have dpos {y : Vec m} (hy : y∈K) : 0 < d y := sq_pos_of_pos (sub hy).2.2
  have cb : ContinuousOn b K := fun _ hy => (continuous_fields D (sub hy).1).1.continuousWithinAt
  have cd : ContinuousOn d K := fun _ hy => ((continuous_fields D (sub hy).1).2.pow 2).continuousWithinAt
  let shift (y : Vec m) := center (b y) (d y) - center 1 1
  let sc (y : Vec m) := Real.sqrt (b y)
  have sp {y : Vec m} (hy : y∈K) : 0 < sc y := Real.sqrt_pos.mpr (bpos hy)
  have cs : ContinuousOn sc K := cb.sqrt
  have ch : ContinuousOn shift K := by
    have z := ((continuousOn_const (c:=(2:ℝ))).mul cb).div cd (fun y hy => (dpos hy).ne')
    exact ((z.log (fun y hy => (div_pos (mul_pos (by norm_num : (0:ℝ)<2) (bpos hy)) (dpos hy)).ne')).div_const 2).sub continuousOn_const
  obtain ⟨A,hA⟩ := hk.bddAbove_image (continuousOn_const.div cs (fun _ hy => (sp hy).ne') :
    ContinuousOn (fun y => Q/sc y) K)
  obtain ⟨S,hS⟩ := hk.bddAbove_image ch.norm
  obtain ⟨J,hJ⟩ := hk.bddAbove_image cs
  obtain ⟨B,hB,box⟩ := area_coercive 1 (by norm_num) (max 0 A) (le_max_left ..)
  let Z := Real.exp (B+S)
  let H := max 1 (max Z (B*J))
  refine ⟨H,le_max_left ..,?_⟩
  intro ε p he hy nz hcap
  let y := p.1
  let l := Real.log (ampPhase D ε p)
  let u := sharpPhase D ε p
  have phy : action D ε p = sc y * envF 1 (l-shift y) (u/sc y) := by
    change area (b y) (d y) (u^2/2 + V (b y) (d y) l) = Real.sqrt (b y) * envF 1 (l-shift y) (u/Real.sqrt (b y))
    simpa only [shift,sub_sub_eq_add_sub,sub_add_eq_add_sub] using
      R4.area_universal (bpos (y:=y) hy) (dpos (y:=y) hy) l u
  have bnd : envF 1 (l-shift y) (u/sc y) ≤ max 0 A := by
    apply LE.le.trans _ (le_max_right ..)
    apply LE.le.trans _ (hA (mem_image_of_mem _ hy))
    apply (le_div_iff₀ (sp hy)).mpr
    rwa [mul_comm,←phy]
  obtain ⟨hl,hu⟩ := box 1 (l-shift y) (u/sc y) (by norm_num) le_rfl bnd
  have hb : |l| ≤ B+S := by
    calc |l| = |(l-shift y) + shift y| := by rw [sub_add_cancel]
         _ ≤ |l-shift y|+|shift y| := abs_add_le .. 
         _ ≤ B+S := add_le_add hl (hS (mem_image_of_mem _ hy))
  have x := Real.exp_log (div_pos nz (Real.sqrt_pos.mpr he))
  change Real.exp l = ampPhase D ε p at x
  have zH : Z ≤ H := (le_max_left ..).trans (le_max_right ..)
  have one : 1/Z ≤ ampPhase D ε p := by
    rw [←x,one_div,show Z⁻¹ = Real.exp (-(B+S)) by rw [Real.exp_neg]]
    exact Real.exp_le_exp.mpr (abs_le.mp hb).1
  have up : ampPhase D ε p ≤ Z := x ▸ Real.exp_le_exp.mpr (abs_le.mp hb).2
  rw [abs_div,abs_of_pos (sp hy)] at hu
  have bu := (div_le_iff₀ (sp hy)).mp hu
  exact ⟨(one_div_le_one_div_of_le (Real.exp_pos _) zH).trans one,up.trans zH,
    bu.trans ((mul_le_mul_of_nonneg_left (hJ (mem_image_of_mem _ hy)) (by linarith)).trans
      ((le_max_right ..).trans (le_max_right ..)))⟩

#print axioms regular_tube
#print axioms sublevel_box
end EoS.R5.Cone.Confinement

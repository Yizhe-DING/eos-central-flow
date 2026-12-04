module
public import EoS.R5ConeActionConfinement
public import EoS.R5ConeAction

/-! Goal: initialize the bounded physical action bootstrap for every allowed
entry point. Progress: compactness and seed action. Next: propagate along the orbit. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Confinement
open Flat (Vec Pt)
open Set Filter R3.Action
open scoped ContDiff Topology
variable {m q : ℕ}

private theorem area_box (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ regular D)
    (M P : ℝ) : ∃ U : ℝ, 1 ≤ U ∧ ∀ ε p, p.1∈K → Real.log (ampPhase D ε p) ∈ Icc (-M) 0 →
    |sharpPhase D ε p| ≤ P → |action D ε p| ≤ U := by
  let a := Robust.slope (reference D)
  let b (y : Vec m) := Robust.sigma2 (reference D) y / 2
  have ap {y : Vec m} (hy : y∈K) : 0 < a y := (sub hy).2.2
  have bp {y : Vec m} (hy : y∈K) : 0 < b y := by
    change 0<(2*Robust.b (reference D) y/(a y)^2)/2
    exact div_pos (div_pos (mul_pos (by norm_num) (sub hy).2.1) (sq_pos_of_pos (ap hy))) (by norm_num)
  have ca : ContinuousOn a K := fun _ hy => (continuous_fields D (sub hy).1).2.continuousWithinAt
  have cb : ContinuousOn b K := by
    have d : ContinuousOn (Robust.b (reference D)) K := fun _ h => (continuous_fields D (sub h).1).1.continuousWithinAt
    exact (((continuousOn_const (c:=(2:ℝ))).mul d).div (ca.pow 2) (fun _ hy => (sq_pos_of_pos (ap hy)).ne')).div_const 2
  let S := K ×ˢ Icc (-M) 0 ×ˢ Icc (-P) P
  have compact : IsCompact S := hk.prod (isCompact_Icc.prod isCompact_Icc)
  let wave (z : Vec m × ℝ × ℝ) : CircleState := (b z.1,z.2.1,z.2.2/a z.1)
  have base : MapsTo (fun z : Vec m × ℝ × ℝ => z.1) S K := fun _ h => h.1
  have cA := ca.comp continuous_fst.continuousOn base
  have cB := cb.comp continuous_fst.continuousOn base
  have cW : ContinuousOn wave S := cB.prodMk ((continuous_snd.fst.continuousOn).prodMk
    ((continuous_snd.snd.continuousOn).div cA (fun _ h => (ap h.1).ne')))
  have cF := physical_differentials.1.continuousOn.comp cW (fun _ h => bp h.1)
  obtain ⟨U,hu⟩ := compact.bddAbove_image (cA.mul cF).norm
  refine ⟨max 1 U,le_max_left ..,?_⟩
  intro ε p hy hl hp
  let z := (p.1,Real.log (ampPhase D ε p),sharpPhase D ε p)
  have hs : z∈S := ⟨hy,hl,abs_le.mp hp⟩
  have u := (hu (mem_image_of_mem _ hs)).trans (le_max_right 1 U)
  have sz : 0 < Robust.sigma2 (reference D) p.1 := by
    have := bp hy
    dsimp [b] at this
    linarith
  change |Robust.action (reference D) ε p| ≤ _
  rw [ConeAction.action_scale (reference D) ε p (ap hy) sz]
  exact u

/-- All entries of bounded depth start with a uniformly bounded physical
action on a regular tube about the entire orbit. The base point may be
displaced from the sheet by its full permitted square-root offset. -/
theorem bounded_seed (D : Data m q) {T : ℝ} {Y : ℝ → Vec m} (hT : 0≤T) (flow : Flow D T Y)
    {B M : ℝ} (hB : 0≤B) :
    ∃ K : Set (Vec m), IsCompact K ∧ K ⊆ regular D ∧ ∃ r U μ : ℝ,
      0<r ∧ 1≤U ∧ 0<μ ∧ (∀ t∈Icc 0 T, ∀ y, ‖y-Y t‖≤r → y∈K) ∧
      ∀ ε E p, 0<ε → ε≤μ → 0≤E → E≤M → Flat.Entry D.flat B ε E (Y 0) p →
        p.1∈K ∧ 0<Flat.amplitude D.flat ε p ∧ |action D ε p|≤U := by
  obtain ⟨K,hk,sub,r,hr,tube⟩ := regular_tube D flow
  obtain ⟨L,slip,_,_,_⟩ := Covariance.coefficient_bounds D hk (fun y hy => (sub hy).1)
  obtain ⟨U,hU,start⟩ := area_box D hk sub M ((L:ℝ)*B)
  let d := r/(B+1)
  have dp : 0<d := div_pos hr (by linarith)
  refine ⟨K,hk,sub,r,U,d^2,hr,hU,sq_pos_of_pos dp,tube,?_⟩
  intro ε E p he hμ hE eM entry
  have ep := Real.sqrt_pos.mpr he
  have small := Real.sqrt_le_iff.mpr ⟨dp.le,hμ⟩
  have br : B*Real.sqrt ε ≤ r := by
    have := (le_div_iff₀ (by linarith : 0 < B+1)).mp small
    nlinarith
  have ref := tube 0 (left_mem_Icc.mpr hT) (Y 0) (by simpa using hr.le)
  have hy := tube 0 (left_mem_Icc.mpr hT) p.1 (entry.2.1.trans br)
  have hsharp := slip.norm_sub_le hy ref
  have s0 : D.flat.s (Y 0) = 2 := (flow 0 (left_mem_Icc.mpr hT)).2.1
  rw [s0,Real.norm_eq_abs] at hsharp
  have bound : |sharpPhase D ε p| ≤ (L:ℝ)*B := by
    rw [sharpPhase,abs_div,abs_of_pos ep]
    apply (div_le_iff₀ ep).mpr
    exact hsharp.trans ((mul_le_mul_of_nonneg_left entry.2.1 L.coe_nonneg).trans_eq (mul_assoc ..).symm)
  have amp : ampPhase D ε p = Real.exp (-E) := by
    unfold ampPhase
    rw [entry.2.2.2,mul_div_cancel_left₀ _ ep.ne']
  have pos : 0 < Flat.amplitude D.flat ε p := entry.2.2.2 ▸ mul_pos ep (Real.exp_pos _)
  have lb : Real.log (ampPhase D ε p) ∈ Icc (-M) 0 := by
    rw [amp,Real.log_exp]
    exact ⟨neg_le_neg eM,neg_nonpos.mpr hE⟩
  exact ⟨hy,pos,start ε p hy lb bound⟩

#print axioms bounded_seed
end EoS.R5.Cone.Confinement

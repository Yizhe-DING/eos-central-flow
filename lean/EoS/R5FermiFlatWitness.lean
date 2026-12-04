module
public import EoS.R5FermiFlatWitnessStatement
public import EoS.R5FlatWitness
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! Target: the A4 flat physical witness. Construct the splitting, tube, flow
and seeds in order. Progress is checked by elaborating this file directly. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.FlatEmbeddingWitness
open Flat (Vec Pt)
open scoped ContDiff

def split : Vec 5 ≃L[ℝ] Pt 2 2 :=
  EuclideanSpace.finAddEquivProd (n := 2) (m := 3)

def orthSplit : Vec 5 ≃ₗᵢ[ℝ] WithLp 2 (Pt 2 2) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (@finSumFinEquiv 2 3).symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 _)

def tangent : Vec 2 →L[ℝ] Vec 5 :=
  split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)

def normal : Vec 3 →ₗᵢ[ℝ] Vec 5 where
  toLinearMap := split.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ _ _)
  norm_map' v := by
    change ‖orthSplit.symm (WithLp.toLp 2 ((0 : Vec 2), v))‖ = ‖v‖
    simp

private theorem inner_split (p q : Pt 2 2) :
    inner ℝ (split.symm p) (split.symm q) = inner ℝ p.1 q.1 + inner ℝ p.2 q.2 :=
  orthSplit.symm.inner_map_map (WithLp.toLp 2 p) (WithLp.toLp 2 q)

def tube (D : Flat.Data 2 2) : OpenPartialHomeomorph (Pt 2 2) (Vec 5) :=
  split.symm.toHomeomorph.toOpenPartialHomeomorph.restrOpen
    (D.openSet ×ˢ Metric.ball 0 1) (D.isOpen.prod Metric.isOpen_ball)

/-- A4's Cartesian loss is the pullback along the orthogonal coordinate split. -/
def physicalData (p : ℝ) : Data 2 2 5 where
  flat := Flat.Witness.flatData p
  metric := Robust.euclideanMetric _
  gamma := tangent
  frame := fun _ => normal
  gamma_smooth := tangent.contDiff.contDiffOn
  frame_smooth := contDiffOn_const
  orthogonal := by
    intro y _ u v
    rw [tangent.fderiv]
    change inner ℝ (split.symm (u,0)) (split.symm (0,v)) = 0
    rw [inner_split]
    simp
  induced := by
    intro y _ u v
    rw [tangent.fderiv]
    change inner ℝ u v = inner ℝ (split.symm (u,0)) (split.symm (v,0))
    rw [inner_split]
    simp
  chart := tube (Flat.Witness.flatData p)
  radius := 1
  radius_pos := zero_lt_one
  source_eq := by simp [tube]
  chart_eq := by
    intro z _
    change split.symm z = split.symm (z.1,0) + split.symm (0,z.2)
    rw [← map_add]
    simp
  inverse_smooth := split.contDiff.contDiffOn
  g := (Flat.Witness.flatData p).g ∘ split
  h := (Flat.Witness.flatData p).h ∘ split
  g_smooth := ((Flat.Witness.flatData p).smoothG.comp split.contDiff).contDiffOn
  h_smooth := ((Flat.Witness.flatData p).smoothH.comp split.contDiff).contDiffOn
  pull_g := by
    intro z _
    change (Flat.Witness.flatData p).g (split (split.symm z)) = _
    rw [split.apply_symm_apply]
  pull_h := by
    intro z _
    change (Flat.Witness.flatData p).h (split (split.symm z)) = _
    rw [split.apply_symm_apply]

private theorem seed_source (p E : ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ μ →
      Flat.Witness.seed ε E ∈ (physicalData p).chart.source := by
  let f := fun ε : ℝ => (Flat.Witness.seed ε E).2
  have hc : ContinuousAt f 0 := by
    dsimp [f, Flat.Witness.seed]
    fun_prop
  have hz : f 0 = 0 := by simp [f, Flat.Witness.seed]
  obtain ⟨δ, hδ, near⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  refine ⟨δ/2, by positivity, ?_⟩
  intro ε he hsmall
  rw [(physicalData p).source_eq]
  refine ⟨Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 16), ?_⟩
  change dist (f ε) 0 < 1
  rw [← hz]
  apply near
  rw [Real.dist_eq, sub_zero, abs_of_pos he]
  linarith

theorem flat_witness : Statement := by
  intro p _
  let F := Flat.Witness.flatData p
  let D := physicalData p
  obtain ⟨_, sl, σ, _⟩ := Flat.Witness.chart_origin F rfl rfl
  obtain ⟨T, Y, ht, hzero, flow⟩ := Flat.exists_flow_arc F 0
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1/16))
    (by change Flat.Witness.sharp 0 = 2; norm_num [Flat.Witness.sharp])
    (by rw [sl]; norm_num) (by rw [σ]; norm_num)
  refine ⟨D, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, T, Y, ht, hzero, ?_, ?_⟩
  · change Robust.kappa (Robust.ofFlat F) 0 = _
    rw [Robust.ofFlat_kappa]; exact Flat.Witness.flat_kappa p
  · exact (Robust.ofFlat_flow F T Y).2 flow
  · intro E _
    obtain ⟨μ, hμ, mem⟩ := seed_source p E
    exact ⟨μ, hμ, fun ε he hs => ⟨mem ε he hs, hzero ▸ Flat.Witness.flat_entry p ε E he⟩⟩

example : type_of% flat_witness = Statement := rfl
#print axioms physicalData
#print axioms flat_witness

end EoS.R5.FermiCore.FlatEmbeddingWitness

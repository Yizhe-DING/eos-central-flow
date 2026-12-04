module
public import EoS.R5FermiGaugeFlat
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! R5-04. Target: reconstruct a physical Fermi tube in the local orthogonal
eigenframe with the same ambient potentials. Progress: compose the two
partial coordinate changes. Next: transport the physical laws at overlaps. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.Gauge
open Flat (Vec Pt)
open Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
variable {m q d : ℕ} {D : Data m q d}

theorem regOp (G : Gauge D.flat) {y : Vec m} (hy : y ∈ G.U) :
    ContDiffAt ℝ ∞ (fun z => (G.O z).toContinuousLinearEquiv.toContinuousLinearMap) y := by
  apply G.reg.contDiffAt.congr_of_eventuallyEq
  filter_upwards [G.op.mem_nhds hy] with z hz
  exact (G.agree hz).symm

theorem regInv (G : Gauge D.flat) {y : Vec m} (hy : y ∈ G.U) :
    ContDiffAt ℝ ∞ (fun z => (G.O z).symm.toContinuousLinearEquiv.toContinuousLinearMap) y := by
  have inv := ContinuousLinearMap.isInvertible_equiv (f:=(G.O y).toContinuousLinearEquiv)
  have sm := (inv.contDiffAt_map_inverse (𝕜:=ℝ) (n:=∞)).comp y (regOp G hy)
  apply sm.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro z
  exact (ContinuousLinearMap.inverse_equiv (G.O z).toContinuousLinearEquiv).symm

def old (G : Gauge D.flat) (p : Pt m q) : Pt m q := (p.1,G.O p.1 p.2)
def newPt (G : Gauge D.flat) (p : Pt m q) : Pt m q := (p.1,(G.O p.1).symm p.2)

theorem regMap (G : Gauge D.flat) {p : Pt m q} (hy : p.1∈G.U) :
    ContDiffAt ℝ ∞ G.old p ∧ ContDiffAt ℝ ∞ G.newPt p :=
  ⟨contDiffAt_fst.prodMk (((regOp G hy).comp p contDiffAt_fst).clm_apply contDiffAt_snd),
    contDiffAt_fst.prodMk (((regInv G hy).comp p contDiffAt_fst).clm_apply contDiffAt_snd)⟩

def change (G : Gauge D.flat) : OpenPartialHomeomorph (Pt m q) (Pt m q) where
  toFun := G.old
  invFun := G.newPt
  source := Prod.fst ⁻¹' G.U
  target := Prod.fst ⁻¹' G.U
  map_source' _ hy := hy
  map_target' _ hy := hy
  left_inv' p _ := by simp [old,newPt]
  right_inv' p _ := by simp [old,newPt]
  continuousOn_toFun p hp := (regMap G hp).1.continuousAt.continuousWithinAt
  continuousOn_invFun p hp := (regMap G hp).2.continuousAt.continuousWithinAt
  open_source := G.op.preimage continuous_fst
  open_target := G.op.preimage continuous_fst

def tube (G : Gauge D.flat) := G.change.trans D.chart

theorem tube_source (G : Gauge D.flat) : G.tube.source = G.U ×ˢ ball 0 D.radius := by
  rw [tube,OpenPartialHomeomorph.trans_source,D.source_eq]
  ext p
  change (p.1∈G.U ∧ (p.1∈D.flat.openSet ∧ G.O p.1 p.2 ∈ ball 0 D.radius)) ↔
    p.1∈G.U ∧ p.2∈ball 0 D.radius
  simp only [mem_ball,dist_zero_right,(G.O p.1).norm_map]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,G.sub h.1,h.2⟩⟩

def metric (G : Gauge D.flat) : Robust.Metric m G.U where
  gram := D.metric.gram
  smooth := D.metric.smooth.mono G.sub
  symm y hy := D.metric.symm y (G.sub hy)
  pos y hy := D.metric.pos y (G.sub hy)

/-- Reconstruct all fields of the ambient Fermi datum on the local patch.
The coordinate change preserves base points and all normal radii. -/
def physical (G : Gauge D.flat) : Data m q d where
  flat := G.flat
  metric := G.metric
  gamma := D.gamma
  frame y := (D.frame y).comp (G.O y).toLinearIsometry
  gamma_smooth := D.gamma_smooth.mono G.sub
  frame_smooth y hy :=
    ((D.frame_smooth.contDiffAt (D.flat.isOpen.mem_nhds (G.sub hy))).clm_comp
      (regOp G hy)).contDiffWithinAt
  orthogonal y hy u v := D.orthogonal y (G.sub hy) u (G.O y v)
  induced y hy u v := D.induced y (G.sub hy) u v
  chart := G.tube
  radius := D.radius
  radius_pos := D.radius_pos
  source_eq := G.tube_source
  chart_eq p hp := D.chart_eq (G.old p) ((OpenPartialHomeomorph.trans_source G.change D.chart ▸ hp).2)
  inverse_smooth z hz := by
    have oldT := (OpenPartialHomeomorph.trans_target G.change D.chart ▸ hz)
    have dy := D.inverse_smooth.contDiffAt (D.chart.open_target.mem_nhds oldT.1)
    exact ((regMap G oldT.2).2.comp z dy).contDiffWithinAt
  g := D.g
  h := D.h
  g_smooth := D.g_smooth.mono (fun _ hz => (OpenPartialHomeomorph.trans_target G.change D.chart ▸ hz).1)
  h_smooth := D.h_smooth.mono (fun _ hz => (OpenPartialHomeomorph.trans_target G.change D.chart ▸ hz).1)
  pull_g p hp := by
    have h := (OpenPartialHomeomorph.trans_source G.change D.chart ▸ hp)
    change D.g (D.chart (G.old p)) = D.flat.g (G.coords p)
    rw [D.pull_g (G.old p) h.2]
    have hy : p.1∈G.U := h.1
    simp [old,coords,G.agree hy]
  pull_h p hp := by
    have h := (OpenPartialHomeomorph.trans_source G.change D.chart ▸ hp)
    change D.h (D.chart (G.old p)) = D.flat.h (G.coords p)
    rw [D.pull_h (G.old p) h.2]
    have hy : p.1∈G.U := h.1
    simp [old,coords,G.agree hy]

theorem physical_adapted (G : Gauge D.flat) : Adapted G.physical := fun _ _ => rfl

#print axioms tube_source
#print axioms physical
#print axioms physical_adapted
end EoS.R5.FermiCore.Gauge

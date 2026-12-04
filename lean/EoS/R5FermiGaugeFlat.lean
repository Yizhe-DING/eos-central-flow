module
public import EoS.R5FermiGaugeCalculus
public import EoS.R5FermiOrthogonalGauge
public import EoS.R5FermiGaugeExtension

/-! R5-04. Target: reconstruct genuine Flat.Data in a local orthogonal
eigenframe for arbitrary input data. Progress: construct the open patch
and verify the flat, eigenvalue and stable gap fields. Next: compose its
coordinate chart with the supplied Fermi chart. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Filter Set
open scoped ContDiff Topology InnerProductSpace
variable {m q : ℕ}

structure Gauge (D : Flat.Data m q) where
  U : Set (Vec m)
  op : IsOpen U
  sub : U ⊆ D.openSet
  O : Vec m → Vec (q+1) ≃ₗᵢ[ℝ] Vec (q+1)
  B : Vec m → Vec (q+1) →L[ℝ] Vec (q+1)
  reg : ContDiff ℝ ∞ B
  agree : EqOn B (fun y => (O y).toContinuousLinearEquiv.toContinuousLinearMap) U
  top : ∀ y∈U, D.v y = O y (axis q) ∨ D.v y = -(O y (axis q))

theorem gauge_at (D : Flat.Data m q) {y : Vec m} (hy : y ∈ D.openSet) :
    ∃ G : Gauge D, y ∈ G.U := by
  obtain ⟨U,O,op,mem,sub,reg,ax⟩ := local_orthogonal_gauge D hy
  obtain ⟨V,B,op',mem',sub',reg',eqn⟩ := local_operator_extension op mem reg
  exact ⟨⟨V,op',sub'.trans sub,O,B,reg',eqn,fun z hz => ax z (sub' hz)⟩,mem'⟩

namespace Gauge
variable {D : Flat.Data m q}

def coords (G : Gauge D) (p : Pt m q) : Pt m q := (p.1,G.B p.1 p.2)
theorem coords_reg (G : Gauge D) : ContDiff ℝ ∞ G.coords := by
  exact contDiff_fst.prodMk ((G.reg.comp contDiff_fst).clm_apply contDiff_snd)

theorem block (G : Gauge D) {y : Vec m} (hy : y ∈ G.U) (w : Vec (q+1)) :
    G.O y (Flat.normalBlock (D.g ∘ G.coords) y w) = Flat.normalBlock D.g y (G.O y w) := by
  have sm : ContDiff ℝ ∞ (fun x => D.g (y,x)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  unfold Flat.normalBlock
  simp only [Function.comp_apply,coords,G.agree hy]
  exact block_isometry (G.O y) sm w

/-- The extension outside the patch is used only for the global regularity
of the coordinate potentials. All spectral conditions are verified inside U. -/
def flat (G : Gauge D) : Flat.Data m q where
  g := D.g ∘ G.coords
  h := D.h ∘ G.coords
  openSet := G.U
  isOpen := G.op
  smoothG := D.smoothG.comp G.coords_reg
  smoothH := D.smoothH.comp G.coords_reg
  s := D.s
  smoothS := D.smoothS.mono G.sub
  v := fun _ => axis q
  gap := D.gap
  gap_pos := D.gap_pos
  gap_le_one := D.gap_le_one
  flat := by
    intro y hy
    refine ⟨by simpa [coords] using (D.flat y (G.sub hy)).1,?_⟩
    apply (G.O y).injective
    simp only [Function.comp_apply,coords,G.agree hy,map_zero,ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    have sm : ContDiff ℝ ∞ (fun x => D.g (y,x)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
    simpa only [map_zero,(D.flat y (G.sub hy)).2] using grad_isometry (G.O y) (sm.differentiable (by simp)) 0
  unit := by simp [axis,EuclideanSpace.single,PiLp.norm_single]
  eig := by
    intro y hy
    apply (G.O y).injective
    rw [G.block hy,map_smul,← Flat.Spectrum.hessian_eq]
    have h := D.eig y (G.sub hy)
    rw [← Flat.Spectrum.hessian_eq] at h
    rcases G.top y hy with hp|hn
    · rwa [hp] at h
    · rw [hn,map_neg,smul_neg,neg_inj] at h
      exact h
  top_sep := fun y hy => D.top_sep y (G.sub hy)
  stable := by
    intro y hy w orth
    have old : inner ℝ (D.v y) (G.O y w)=0 := by
      rcases G.top y hy with h|h <;> simp [h,(G.O y).inner_map_map,orth]
    have h := D.stable y (G.sub hy) (G.O y w) old
    rw [← G.block hy,(G.O y).inner_map_map,(G.O y).norm_map] at h
    exact h

#print axioms gauge_at
#print axioms Gauge.flat
end Gauge
end EoS.R5.FermiCore

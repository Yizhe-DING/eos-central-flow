module
public import EoS.R5FermiGaugeFlat
public import EoS.R5FermiCoreStatement

/-! R5-04. Target: cover the whole compact trajectory by finitely many
adapted charts with spatial and temporal overlap. Progress: retain compact
closed balls inside each chart. Next: use a single chart for adjoining GD
steps even when one time crosses the regular grid boundary. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec)
open Filter Metric Set
open scoped Topology
variable {m q d : ℕ}

/-- The fixed slow-time mesh, chart choices and compact cores are independent
of the step size. Each chart still covers a spatial buffer at every nearby
time out to twice the mesh width. -/
theorem finite_gauge_cover (D : Data m q d) {T : ℝ} (hT : 0 ≤ T) {Y : ℝ → Vec m}
    (flow : Cone.Flow (asCone D) T Y) :
    ∃ (τ r : ℝ) (N : ℕ), 0<τ ∧ 0<r ∧ T≤N*τ ∧
      ∃ (G : Fin (N+1) → Gauge D.flat) (K : Fin (N+1) → Set (Vec m)),
        ∀ j, IsCompact (K j) ∧ K j ⊆ (G j).U ∧
        ∀ t∈Icc 0 T, |t-min T ((j.val:ℝ)*τ)|≤2*τ → closedBall (Y t) r ⊆ K j := by
  classical
  have yc : ContinuousOn Y (Icc 0 T) := fun t ht => (flow t ht).2.2.2.2.continuousWithinAt
  have compact := isCompact_Icc.image_of_continuousOn yc
  have cover : Y '' Icc 0 T ⊆ ⋃ G : Gauge D.flat, G.U := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨G,mem⟩ := gauge_at D.flat (flow t ht).1
    exact mem_iUnion.mpr ⟨G,mem⟩
  obtain ⟨R,hR,balls⟩ := lebesgue_number_lemma_of_metric compact (fun G : Gauge D.flat => G.op) cover
  let r := R/4
  have hr : 0<r := by dsimp [r]; positivity
  have uni := isCompact_Icc.uniformContinuousOn_of_continuous yc
  obtain ⟨a,ha,variation⟩ := Metric.uniformContinuousOn_iff.mp uni r hr
  let τ := a/4
  have htau : 0<τ := by dsimp [τ]; positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (T/τ)
  have length : T≤(N:ℝ)*τ := (div_le_iff₀ htau).mp hN
  let t₀ (j : Fin (N+1)) := min T ((j.val:ℝ)*τ)
  have mem (j : Fin (N+1)) : t₀ j∈Icc 0 T := ⟨le_min hT (by positivity), min_le_left ..⟩
  choose G hG using (fun j : Fin (N+1) => balls (Y (t₀ j)) (mem_image_of_mem Y (mem j)))
  refine ⟨τ,r,N,htau,hr,length,G,fun j => closedBall (Y (t₀ j)) (2*r),?_⟩
  intro j
  refine ⟨isCompact_closedBall _ _,(closedBall_subset_ball (show 2*r<R by dsimp [r]; linarith)).trans (hG j),?_⟩
  intro t ht near y hy
  have td : dist t (t₀ j)<a := by
    rw [Real.dist_eq]
    change |t-t₀ j|≤2*τ at near
    dsimp [τ] at near
    linarith
  have yd := variation t ht (t₀ j) (mem j) td
  exact mem_closedBall.mpr ((dist_triangle y (Y t) (Y (t₀ j))).trans
    (by linarith [mem_closedBall.mp hy]))

#print axioms finite_gauge_cover
end EoS.R5.FermiCore

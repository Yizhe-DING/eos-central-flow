module
public import EoS.R5FermiPatchExtend

/-! R5-04. Target: global physical tracking and action in the arbitrary
supplied normal frame. Progress: induct along a fixed finite chart mesh,
using overlap to restart each segment. Next: combine with the global
window law for the full frozen S-core. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.Patch
open Flat (Vec Pt)
open Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
variable {m q d : ℕ}

theorem through_all (hm : 1≤m) (D : Data m q d) (core : Cone.SplitCoreStatement)
    {Y : ℝ → Vec m} {T B M : ℝ} (hT : 0≤T) (flow : Cone.Flow (asCone D) T Y) (hB : 0≤B) (hM : 0≤M) :
    Through D Y T B M := by
  obtain ⟨τ,r,N,hτ,hr,hN,G,K,cover⟩ := finite_gauge_cover D hT flow
  have chunks (j : ℕ) (hj : j ≤ N) : Through D Y (min T ((j:ℝ)*τ)) B M := by
    induction j with
    | zero => simpa [min_eq_right hT] using start hm D core hT flow hB hM
    | succ j ih =>
      have jN := (Nat.le_succ j).trans hj
      have old := ih jN
      have step : (j:ℝ)*τ ≤ (j+1:ℕ)*τ := by push_cast; nlinarith
      by_cases endT : T≤(j:ℝ)*τ
      · rw [min_eq_left endT] at old
        rwa [min_eq_left (endT.trans step)]
      have notEnd := le_of_lt (lt_of_not_ge endT)
      rw [min_eq_right notEnd] at old
      let g : Fin (N+1) := ⟨j,Nat.lt_succ_of_le jN⟩
      let s := (j:ℝ)*τ
      let u := max 0 (s-τ)
      let v := min T ((j+1:ℕ)*τ)
      have s0 : 0≤s := by dsimp [s]; positivity
      have hu : 0≤u := le_max_left ..
      have us : u≤s := max_le s0 (by linarith)
      have sv : s≤v := le_min notEnd step
      have vt : v≤T := min_le_left ..
      have inside (t : ℝ) (ht : t∈Icc u v) : closedBall (Y t) r ⊆ (G g).U := by
        apply ((cover g).2.2 t ⟨hu.trans ht.1,ht.2.trans vt⟩ _).trans (cover g).2.1
        change |t-min T s|≤2*τ
        rw [min_eq_right notEnd]
        have lo : s-τ≤t := (le_max_right ..).trans ht.1
        have hi : t≤s+τ := ht.2.trans ((min_le_right ..).trans_eq (by dsimp [s]; push_cast; ring))
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have room : u=0 ∨ u+τ≤s := by
        by_cases small : s≤τ
        · exact Or.inl (max_eq_left (by linarith))
        · right
          rw [show u=s-τ from max_eq_right (by linarith)]
          linarith
      exact extend hm D core hT flow hB old hu us sv vt hτ room hr (G g)
        (inside u ⟨le_rfl,us.trans sv⟩)
        (fun t ht => inside t ht (mem_closedBall_self hr.le))
  simpa only [min_eq_left hN] using chunks N le_rfl

/-- The uniform coordinate estimates yield the prescribed ambient position
and the original action for every physical iterate on the whole slow arc. -/
theorem physical_laws (D : Data m q d) {Y : ℝ → Vec m} {T B M : ℝ}
    (flow : Cone.Flow (asCone D) T Y) (pre : Through D Y T B M) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ ε E p, 0<ε → ε≤μ → 0≤E → E≤M →
      p∈D.chart.source → Flat.Entry D.flat B ε E (Y 0) p → ∀ k : ℕ, k*ε≤T →
      let z := orbit D ε p k
      let q := D.chart.symm z
      z ∈ D.chart.target ∧ ‖z-D.gamma (Y (k*ε))‖ ≤ C*Real.sqrt (ε*(1+E)) ∧
        0 < Flat.amplitude D.flat ε q ∧
        |Cone.action (asCone D) ε q-Cone.action (asCone D) ε p *
          Real.exp (∫ t in (0:ℝ)..(k*ε), Cone.kappa (asCone D) (Y t))|≤C*Real.sqrt ε := by
  obtain ⟨K,hK,sub,r,hr,tube⟩ := Cone.Covariance.compact_tube _ flow
  obtain ⟨A,μ,hA,hμ,law⟩ := pre
  have ap : 0<A := zero_lt_one.trans_le hA
  have loc : LocallyLipschitzOn K D.gamma := by
    intro x hx
    have sm := D.gamma_smooth.contDiffAt (D.flat.isOpen.mem_nhds (sub hx))
    obtain ⟨L,V,mem,lip⟩ := (sm.of_le (by simp : (1:WithTop ℕ∞)≤∞)).exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds mem,lip⟩
  obtain ⟨L,lip⟩ := loc.exists_lipschitzOnWith_of_compact hK
  let C := ((L:ℝ)+1)*A
  have ac : A≤C := le_mul_of_one_le_left ap.le (by linarith [L.coe_nonneg])
  refine ⟨C,min μ ((r/A)^2),ap.trans_le ac,lt_min hμ (sq_pos_of_pos (div_pos hr ap)),?_⟩
  intro ε E p he sm hE eM src entry k hk
  let δ := Real.sqrt ε
  have δp : 0<δ := Real.sqrt_pos.mpr he
  have H := law ε E p he (sm.trans (min_le_left ..)) hE eM src entry k hk
  let q := foot D ε p k
  let y := Y (k*ε)
  have time : (k:ℝ)*ε∈Icc 0 T := ⟨by positivity,hk⟩
  have small := (Real.sqrt_le_sqrt (sm.trans (min_le_right ..))).trans_eq (Real.sqrt_sq (div_nonneg hr.le ap.le))
  have inK := tube _ time q.1 (H.base.trans (by simpa [mul_comm] using (le_div_iff₀ ap).mp small))
  have yK := tube _ time y (by simpa [y] using hr.le)
  have ga := (lip.norm_sub_le inK yK).trans (mul_le_mul_of_nonneg_left H.base L.coe_nonneg)
  have inv : D.chart q=orbit D ε p k := D.chart.right_inv H.inside
  have z : orbit D ε p k-D.gamma y = (D.gamma q.1-D.gamma y)+D.frame q.1 q.2 := by
    rw [←inv,D.chart_eq q (D.chart.map_target H.inside)]
    abel
  have pos : ‖orbit D ε p k-D.gamma y‖≤C*δ := by
    rw [z]
    apply (norm_add_le ..).trans
    rw [LinearIsometry.norm_map]
    exact (add_le_add ga H.normal).trans_eq (by dsimp [C,δ]; ring)
  have amp : 0<Flat.amplitude D.flat ε q := (div_pos_iff_of_pos_right δp).mp ((one_div_pos.mpr ap).trans_le H.lo)
  have more := Real.sqrt_le_sqrt (show ε≤ε*(1+E) by nlinarith [mul_nonneg he.le hE])
  exact ⟨H.inside,pos.trans (mul_le_mul_of_nonneg_left more (ap.le.trans ac)),amp,
    H.drift.trans (mul_le_mul_of_nonneg_right ac δp.le)⟩

#print axioms through_all
#print axioms physical_laws
end EoS.R5.FermiCore.Patch

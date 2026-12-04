module
public import EoS.R5FermiPatchClock
public import EoS.R5FermiGaugeSegment
public import EoS.R5FermiGaugeCover

/-! R5-04. Target: propagate the actual physical-law bounds along a finite
chain of chart neighborhoods. Progress: retain the admissible entrance
data, regular chart preimages and original area in every prefix. Next:
apply the uniform extension at each fixed time mesh point. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.Patch
open Flat (Vec Pt)
open Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
variable {m q d : ℕ}

def foot (D : Data m q d) (ε : ℝ) (p : Pt m q) (k : ℕ) := D.chart.symm (orbit D ε p k)

/-- All quantities refer to the ambient iterate and its original chart
preimage. The stable norm is needed at the next chart entrance. -/
structure Bounds (D : Data m q d) (Y : ℝ → Vec m) (C ε : ℝ) (p : Pt m q) (k : ℕ) : Prop where
  inside : orbit D ε p k∈D.chart.target
  base : ‖(foot D ε p k).1-Y (k*ε)‖≤C*Real.sqrt ε
  normal : ‖(foot D ε p k).2‖≤C*Real.sqrt ε
  stable : ‖Flat.perp D.flat (foot D ε p k).1 (foot D ε p k).2‖≤C*ε
  lo : 1/C≤Cone.Confinement.ampPhase (asCone D) ε (foot D ε p k)
  hi : Cone.Confinement.ampPhase (asCone D) ε (foot D ε p k)≤C
  drift : |Cone.action (asCone D) ε (foot D ε p k)-Cone.action (asCone D) ε p*gain D Y 0 (k*ε)|≤C*Real.sqrt ε

def Through (D : Data m q d) (Y : ℝ → Vec m) (t B M : ℝ) : Prop :=
  ∃ C μ : ℝ, 1≤C ∧ 0<μ ∧ ∀ ε E p, 0<ε → ε≤μ → 0≤E → E≤M →
    p∈D.chart.source → Flat.Entry D.flat B ε E (Y 0) p → ∀ k : ℕ, k*ε≤t → Bounds D Y C ε p k

theorem Bounds.mono {D : Data m q d} {Y : ℝ → Vec m} {A C ε : ℝ} {p : Pt m q} {k : ℕ}
    (h : Bounds D Y A ε p k) (ha : 0<A) (hc : A≤C) (he : 0≤ε) : Bounds D Y C ε p k := by
  have cmp := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg ε)
  exact ⟨h.inside,h.base.trans cmp,h.normal.trans cmp,h.stable.trans (mul_le_mul_of_nonneg_right hc he),
    (one_div_le_one_div_of_le ha hc).trans h.lo,h.hi.trans hc,h.drift.trans cmp⟩

theorem start (hm : 1≤m) (D : Data m q d) (core : Cone.SplitCoreStatement)
    {Y : ℝ → Vec m} {T B M : ℝ} (hT : 0≤T) (flow : Cone.Flow (asCone D) T Y) (hB : 0≤B) (hM : 0≤M) :
    Through D Y 0 B M := by
  obtain ⟨G,mem⟩ := gauge_at D.flat (flow 0 (left_mem_Icc.mpr hT)).1
  obtain ⟨r,hr,inU⟩ := Metric.mem_nhds_iff.mp (G.op.mem_nhds mem)
  have f₀ : Cone.Flow (asCone D) 0 Y := by
    intro t ht
    have inc : Icc (0:ℝ) 0 ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT
    obtain ⟨hy,hs,sa,b,der⟩ := flow t (inc ht)
    exact ⟨hy,hs,sa,b,der.mono inc⟩
  have path : MapsTo Y (Icc 0 0) G.U := by rintro t ht; rwa [show t=0 from le_antisymm ht.2 ht.1]
  have gg (t : ℝ) (ht : t∈Icc 0 0) : gain D Y 0 t≤1 := by rw [show t=0 from le_antisymm ht.2 ht.1]; simp [gain]
  have E1 : Real.exp (-M)≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hM)
  obtain ⟨C,μ,hC,hμ,law⟩ := Gauge.segment hm G core le_rfl f₀ path gg hB le_rfl (Real.exp_pos _) E1
  have small := div_pos hr (show 0<B+1 by linarith)
  refine ⟨C,min μ ((r/(B+1))^2),hC,lt_min hμ (sq_pos_of_pos small),?_⟩
  intro ε E p he sm hE eM src entry k hk
  have δ := (Real.sqrt_le_sqrt (sm.trans (min_le_right ..))).trans_eq (Real.sqrt_sq small.le)
  have pr : B*Real.sqrt ε<r := by
    have h := (le_div_iff₀ (by linarith : 0<B+1)).mp δ
    nlinarith only [h,Real.sqrt_pos.mpr he]
  have py : p.1∈G.U := inU (mem_ball.mpr (by rw [dist_eq_norm]; exact entry.2.1.trans_lt pr))
  have lower : Real.exp (-M)*Real.sqrt ε≤Flat.amplitude D.flat ε p := by
    rw [entry.2.2.2,mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg eM)) (Real.sqrt_nonneg ε)
  have upper : Flat.amplitude D.flat ε p≤1*Real.sqrt ε := by
    rw [entry.2.2.2,one_mul]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hE))
  have res := (law ε p he (sm.trans (min_le_left ..)) src py entry.2.1 entry.2.2.1 lower upper).1 k hk
  exact ⟨res.1,res.2.1,res.2.2.1,res.2.2.2.1,res.2.2.2.2.1,res.2.2.2.2.2.1,res.2.2.2.2.2.2⟩

theorem continued_orbit (D : Data m q d) (ε : ℝ) (p : Pt m q) (i j : ℕ)
    (hi : orbit D ε p i∈D.chart.target) :
    orbit D ε (foot D ε p i) j = orbit D ε p (i+j) := by
  change (gd D ε)^[j] (D.chart (D.chart.symm (orbit D ε p i))) = _
  rw [D.chart.right_inv hi]
  unfold orbit
  rw [Nat.add_comm i j,Function.iterate_add_apply]

#print axioms start
#print axioms continued_orbit
end EoS.R5.FermiCore.Patch

module
public import EoS.R5FermiGaugeObservables
public import EoS.R5FermiRestartPrefix
public import EoS.R5FermiRestartWindow

/-! R5-04. Target: restart the physical estimates in the originally supplied
frame over any one adapted chart. Progress: transport the actual orbit,
the spectral tilt, the integrated rate, and the complete window. Next:
cover a fixed compact time arc with finitely many such segments. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.Gauge
open Flat (Vec Pt)
open Filter Set
open scoped ContDiff Topology InnerProductSpace
variable {m q d : ℕ} {D : Data m q d}

theorem old_new (G : Gauge D.flat) (p : Pt m q) : G.old (G.newPt p) = p := by simp [old,newPt]
theorem new_old (G : Gauge D.flat) (p : Pt m q) : G.newPt (G.old p) = p := by simp [old,newPt]

theorem new_src (G : Gauge D.flat) {p : Pt m q} (src : p∈D.chart.source) (hy : p.1∈G.U) :
    G.newPt p ∈ G.physical.chart.source := by
  change _ ∈ G.tube.source
  rw [G.tube_source]
  have h := (D.source_eq ▸ src).2
  exact ⟨hy,by simpa [newPt,Metric.mem_ball] using h⟩

theorem flow_on (G : Gauge D.flat) {Y : ℝ → Vec m} {T : ℝ} (flow : Cone.Flow (asCone D) T Y)
    (inU : MapsTo Y (Icc 0 T) G.U) : Cone.Flow (asCone G.physical) T Y := by
  intro t ht
  obtain ⟨_,hs,sa,sb,dy⟩ := flow t ht
  refine ⟨inU ht,hs,sa,?_,?_⟩
  · change 0<Cone.sigma2 (asCone G.physical) (Y t)
    rwa [variance_eq]
  · change HasDerivWithinAt Y (Robust.flowField (reference G.physical) (Y t)) _ _
    rwa [flow_field_eq]

theorem integrated (G : Gauge D.flat) {Y : ℝ → Vec m} {T t : ℝ} (ht : t∈Icc 0 T)
    (inU : MapsTo Y (Icc 0 T) G.U) :
    (∫ x in (0:ℝ)..t, Cone.kappa (asCone G.physical) (Y x)) = ∫ x in (0:ℝ)..t, Cone.kappa (asCone D) (Y x) := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ht.1] at hx
  exact G.kappa_eq (inU ⟨hx.1,hx.2.trans ht.2⟩)

theorem new_amp (G : Gauge D.flat) {p : Pt m q} (hy : p.1∈G.U) (ε : ℝ) :
    Flat.amplitude G.flat ε (G.newPt p) = Flat.amplitude D.flat ε p := by
  rw [G.amplitude_eq (p:=G.newPt p) hy,G.old_new]

theorem new_stable (G : Gauge D.flat) {p : Pt m q} (hy : p.1∈G.U) :
    ‖Flat.perp G.flat p.1 (G.newPt p).2‖ = ‖Flat.perp D.flat p.1 p.2‖ := by
  rw [← (G.O p.1).norm_map, G.perp_eq hy]
  simp [newPt]

theorem segment (hm : 1≤m) (G : Gauge D.flat) (core : Cone.SplitCoreStatement)
    {Y : ℝ → Vec m} {T : ℝ} (hT : 0≤T) (flow : Cone.Flow (asCone D) T Y) (inU : MapsTo Y (Icc 0 T) G.U)
    {H B c low : ℝ} (gain : ∀ t∈Icc 0 T, Real.exp (∫ x in (0:ℝ)..t, Cone.kappa (asCone D) (Y x)) ≤ H)
    (hB : 0≤B) (hc : 1≤c) (hl : 0<low) (hlc : low≤c) :
    ∃ C μ : ℝ, 1≤C ∧ 0<μ ∧ ∀ ε p, 0<ε → ε≤μ → p∈D.chart.source → p.1∈G.U →
      ‖p.1-Y 0‖≤B*Real.sqrt ε → ‖Flat.perp D.flat p.1 p.2‖≤B*ε →
      low*Real.sqrt ε ≤ Flat.amplitude D.flat ε p → Flat.amplitude D.flat ε p ≤ c*Real.sqrt ε →
      (∀ k : ℕ, k*ε≤T → let z := orbit D ε p k; let q := D.chart.symm z
        z∈D.chart.target ∧ ‖q.1-Y (k*ε)‖≤C*Real.sqrt ε ∧ ‖q.2‖≤C*Real.sqrt ε ∧
        ‖Flat.perp D.flat q.1 q.2‖≤C*ε ∧
        1/C≤Cone.Confinement.ampPhase (asCone D) ε q ∧ Cone.Confinement.ampPhase (asCone D) ε q≤C ∧
        |Cone.action (asCone D) ε q-Cone.action (asCone D) ε p *
          Real.exp (∫ t in (0:ℝ)..(k*ε), Cone.kappa (asCone D) (Y t))|≤C*Real.sqrt ε) ∧
      (∀ k L : ℕ, 0<L → ((k+L:ℕ):ℝ)*ε≤T → ∀ u w : Vec d, ‖u‖≤1 → ‖w‖≤1 →
        |Rescale.moment D ε p k L u w / (L*ε) - Rescale.target D (Y (k*ε)) u w| ≤
          C*(Real.sqrt ε + 1/(L*Real.sqrt ε) + L*ε)) := by
  have f := G.flow_on flow inU
  have gb (t : ℝ) (ht : t∈Icc 0 T) : Real.exp (∫ x in (0:ℝ)..t, Cone.kappa (asCone G.physical) (Y x)) ≤ H := by
    rw [G.integrated ht inU]
    exact gain _ ht
  obtain ⟨A,s,hA,hs,pre⟩ := Rescale.restart_prefix hm G.physical G.physical_adapted core hT f gb hB hc hl hlc
  obtain ⟨J,r,hJ,hr,win⟩ := Rescale.restart_window hm G.physical G.physical_adapted core hT f hB hc hl hlc
  let C := max A J
  have ac : A≤C := le_max_left ..
  have jc : J≤C := le_max_right ..
  refine ⟨C,min s r,hA.trans ac,lt_min hs hr,?_⟩
  intro ε p he hsmall src hy base stable lo up
  let q := G.newPt p
  have ns := G.new_src src hy
  have st : ‖Flat.perp G.flat q.1 q.2‖≤B*ε := (G.new_stable hy).le.trans stable
  have eA := G.new_amp hy ε
  have pr := pre ε q he (hsmall.trans (min_le_left ..)) ns base st (lo.trans_eq eA.symm) (eA.le.trans up)
  have w := win ε q he (hsmall.trans (min_le_right ..)) ns base st (lo.trans_eq eA.symm) (eA.le.trans up)
  have or (j : ℕ) : orbit G.physical ε q j = orbit D ε p j := by rw [G.same_orbit,old_new]
  have action0 := G.action_eq (p:=q) hy ε
  rw [old_new] at action0
  constructor
  · intro k hk
    let z := orbit D ε p k
    let v := D.chart.symm z
    have Hk := pr k hk
    dsimp only at Hk ⊢
    rw [or] at Hk
    obtain ⟨tz,rg,y,n,s,lo,up,dr⟩ := Hk
    have mem : v.1∈G.U := rg.1
    have oldT : z∈D.chart.target := (OpenPartialHomeomorph.trans_target G.change D.chart ▸ tz).1
    have nt : ‖(G.newPt v).2‖ = ‖v.2‖ := (G.O v.1).symm.norm_map _
    have S := G.new_stable (p:=v) mem
    have amp := G.new_amp (p:=v) mem ε
    have phase : Cone.Confinement.ampPhase (asCone G.physical) ε (G.newPt v) =
        Cone.Confinement.ampPhase (asCone D) ε v := congrArg (fun z => z/Real.sqrt ε) amp
    have av := G.action_eq (p:=G.newPt v) mem ε
    rw [G.old_new] at av
    change |Cone.action (asCone G.physical) ε (G.newPt v) - Cone.action (asCone G.physical) ε q * _|≤_ at dr
    rw [av,action0,G.integrated ⟨by positivity,hk⟩ inU] at dr
    refine ⟨oldT,y.trans (mul_le_mul_of_nonneg_right ac (Real.sqrt_nonneg _)),
      nt.symm.le.trans (n.trans (mul_le_mul_of_nonneg_right ac (Real.sqrt_nonneg _))),
      S.symm.le.trans (s.trans (mul_le_mul_of_nonneg_right ac he.le)),?_,?_,
      dr.trans (mul_le_mul_of_nonneg_right ac (Real.sqrt_nonneg _))⟩
    · exact (one_div_le_one_div_of_le (zero_lt_one.trans_le hA) ac).trans (lo.trans_eq phase)
    · exact phase.symm.le.trans (up.trans ac)
  · intro k L hL endT u v hu hv
    have law := w k L hL endT u v hu hv
    have moment : Rescale.moment G.physical ε q k L u v = Rescale.moment D ε p k L u v := by
      unfold Rescale.moment
      simp only [or,G.same_displacement]
    have start : (k:ℝ)*ε∈Icc 0 T := ⟨by positivity,(mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_add_right k L : (k:ℝ)≤(k+L:ℕ)) he.le).trans endT⟩
    rw [moment,show Rescale.target G.physical (Y (k*ε)) u v = Rescale.target D (Y (k*ε)) u v
      from G.covariance_target (inU start) u v] at law
    exact law.trans (mul_le_mul_of_nonneg_right jc (by positivity))

#print axioms segment
end EoS.R5.FermiCore.Gauge

module
public import EoS.R5FermiWindowSegment
public import EoS.R5FermiPatchMoment

/-! Any short window, including one crossing a grid boundary, fits in the
forward overlap of the chart picked at its initial time. Uniformize the
chart constants over the finite cover and move the target to the exact clock. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.Patch
open Flat (Vec Pt)
open Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
variable {m q d : ℕ}

theorem short_window (hm : 1≤m) (D : Data m q d) (core : Cone.SplitCoreStatement)
    {Y : ℝ → Vec m} {T B M : ℝ} (hT : 0≤T) (flow : Cone.Flow (asCone D) T Y)
    (pre : Through D Y T B M) :
    ∃ C μ τ : ℝ, 0<C ∧ 0<μ ∧ 0<τ ∧ ∀ ε E p, 0<ε → ε≤μ → 0≤E → E≤M →
      p∈D.chart.source → Flat.Entry D.flat B ε E (Y 0) p → ∀ k L : ℕ, 0<L → ((k+L:ℕ):ℝ)*ε≤T →
      L*ε≤τ → ∀ u w : Vec d, ‖u‖≤1 → ‖w‖≤1 →
        |Rescale.moment D ε p k L u w/(L*ε)-Rescale.target D (Y (k*ε)) u w|≤
          C*(Real.sqrt ε+1/(L*Real.sqrt ε)+L*ε) := by
  obtain ⟨τ,r,N,hτ,hr,hN,G,K,cover⟩ := finite_gauge_cover D hT flow
  obtain ⟨F,hF,targ⟩ := target_on_arc D hT flow
  let a (i : Fin (N+1)) := min T ((i:ℕ)*τ)
  let b (i : Fin (N+1)) := min T (a i+2*τ)
  have ar (i) : a i∈Icc 0 T := ⟨le_min hT (by positivity), min_le_left ..⟩
  have ab (i) : a i≤b i := le_min (ar i).2 (by linarith)
  have bt (i) : b i≤T := min_le_left ..
  have inside i (s : ℝ) (hs : s∈Icc (a i) (b i)) : closedBall (Y s) r ⊆ (G i).U := by
    apply ((cover i).2.2 s ⟨(ar i).1.trans hs.1,hs.2.trans (bt i)⟩ _).trans (cover i).2.1
    change |s-a i|≤2*τ
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith only [hs.2.trans (show b i ≤ a i+2*τ from min_le_right ..)]
  choose C μ hC hμ localLaw using (fun i => window_from_entrance hm D core hT flow pre
    (ar i).1 (ab i) (bt i) hr (G i) (inside i _ ⟨le_rfl,ab i⟩)
    (fun s hs => inside i s hs (mem_closedBall_self hr.le)))
  let W := Finset.univ.sup' Finset.univ_nonempty C
  let v := Finset.univ.inf' Finset.univ_nonempty μ
  have cw (i) : C i≤W := Finset.le_sup' C (Finset.mem_univ i)
  have vm (i) : v≤μ i := Finset.inf'_le μ (Finset.mem_univ i)
  have vp : 0<v := (Finset.lt_inf'_iff _).mpr (fun i _ => hμ i)
  have wp : 0<W := (zero_lt_one.trans_le (hC 0)).trans_le (cw 0)
  refine ⟨W+F,min v 1,τ,add_pos wp hF,lt_min vp zero_lt_one,hτ,?_⟩
  intro ε E p he sm hE eM src entry k L hl endpt short u w un wn
  let y := (k:ℝ)*ε
  have y0 : 0≤y := by dsimp [y]; positivity
  have bound : y+(L:ℝ)*ε≤T := by simpa [y,Nat.cast_add,add_mul] using endpt
  have yt : y≤T := by linarith only [bound,mul_nonneg (Nat.cast_nonneg L) he.le]
  let n := ⌊y/τ⌋₊
  have low : (n:ℝ)*τ≤y := (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg y0 hτ.le))
  have high : y<((n:ℝ)+1)*τ := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (y/τ))
  have nN : n≤N := by exact_mod_cast le_of_mul_le_mul_right (low.trans (yt.trans hN)) hτ
  let i : Fin (N+1) := ⟨n,Nat.lt_succ_of_le nN⟩
  have ai : a i=(n:ℝ)*τ := min_eq_right (low.trans yt)
  have first : a i≤y := ai ▸ low
  have last : ((k+L:ℕ):ℝ)*ε≤b i := by
    apply le_min endpt
    rw [ai,Nat.cast_add,add_mul]
    change y+L*ε≤_
    linarith only [high,short]
  obtain ⟨t,tm,near,win⟩ := localLaw i ε E p he ((sm.trans (min_le_left ..)).trans (vm i)) hE eM src entry k L hl first last
  have shift := ((targ u w un wn).2 t tm y ⟨y0,yt⟩).trans (mul_le_mul_of_nonneg_left near hF.le)
  let Dlt := Real.sqrt ε+1/(L*Real.sqrt ε)+L*ε
  have de : ε≤Dlt := by dsimp [Dlt]; linarith only [Real.sqrt_nonneg ε,show 0≤1/((L:ℝ)*Real.sqrt ε) by positivity,
    le_mul_of_one_le_left he.le (show 1≤(L:ℝ) by exact_mod_cast hl)]
  have localBound := (win u w un wn).trans (mul_le_mul_of_nonneg_right (cw i) (he.le.trans de))
  exact (abs_sub_le _ (Rescale.target D (Y t) u w) _).trans
    ((add_le_add localBound (shift.trans (mul_le_mul_of_nonneg_left de hF.le))).trans_eq (add_mul ..).symm)

#print axioms short_window
end EoS.R5.FermiCore.Patch

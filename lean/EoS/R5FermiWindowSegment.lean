module
public import EoS.R5FermiPatchPrefix

/-! Read any complete covariance window whose start follows a fixed chart
entrance. Ceiling the entrance time leaves a clock error smaller than one
GD step. The restarted window is exactly the original sum. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.Patch
open Flat (Vec Pt)
open Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
variable {m q d : ℕ}

theorem window_from_entrance (hm : 1≤m) (D : Data m q d) (core : Cone.SplitCoreStatement)
    {Y : ℝ → Vec m} {T B M a b r : ℝ} (hT : 0≤T) (flow : Cone.Flow (asCone D) T Y)
    (pre : Through D Y T B M) (ha : 0≤a) (hab : a≤b) (hb : b≤T) (hr : 0<r) (g : Gauge D.flat)
    (tube : closedBall (Y a) r ⊆ g.U) (inG : MapsTo Y (Icc a b) g.U) :
    ∃ C μ : ℝ, 1≤C ∧ 0<μ ∧ ∀ ε E p, 0<ε → ε≤μ → 0≤E → E≤M →
      p∈D.chart.source → Flat.Entry D.flat B ε E (Y 0) p → ∀ k L : ℕ, 0<L → a≤k*ε →
      ((k+L:ℕ):ℝ)*ε≤b → ∃ t∈Icc 0 T, |t-k*ε|≤ε ∧ ∀ u w : Vec d, ‖u‖≤1 → ‖w‖≤1 →
        |Rescale.moment D ε p k L u w / (L*ε)-Rescale.target D (Y t) u w|≤
          C*(Real.sqrt ε+1/(L*Real.sqrt ε)+L*ε) := by
  obtain ⟨A,μ₀,hA,hμ₀,law⟩ := pre
  obtain ⟨V,_,_,lip,_⟩ := Cone.Covariance.flow_bounds _ hT flow
  obtain ⟨H,_,upper,_⟩ := gain_shift (rate_continuous D flow)
  let Z (x : ℝ) := Y (a+x)
  let P := A+V
  have ap : 0<A := zero_lt_one.trans_le hA
  have pp : 0<P := add_pos_of_pos_of_nonneg ap V.coe_nonneg
  have time (s : ℝ) (hs : s∈Icc 0 (b-a)) : a+s∈Icc a b := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have start : a∈Icc 0 T := ⟨ha,hab.trans hb⟩
  have gg (t : ℝ) (ht : t∈Icc 0 (b-a)) : gain D Z 0 t≤H := by
    rw [show gain D Z 0 t = gain D Y a (a+t) from shifted_gain ..]
    exact upper _ start _ (sub (time _ ht))
  have small : 1/A≤A := (one_div_le_one_div_of_le zero_lt_one hA).trans (by simpa using hA)
  obtain ⟨J,c,hJ,hc,localLaw⟩ := Gauge.segment hm g core (sub_nonneg.mpr hab)
    (shifted_flow D flow ha hb) (fun s hs => inG (time s hs)) gg pp.le hA (one_div_pos.mpr ap) small
  refine ⟨J,min (min μ₀ c) (min 1 ((r/P)^2)),hJ,by positivity,?_⟩
  intro ε E p he sm hE eM src entry k L hL ak endpt
  obtain ⟨sm1,sm2⟩ := le_min_iff.mp sm
  obtain ⟨eμ,ec⟩ := le_min_iff.mp sm1
  obtain ⟨e1,er⟩ := le_min_iff.mp sm2
  let i := ⌈a/ε⌉₊
  have ik : i≤k := Nat.ceil_le.mpr ((div_le_iff₀ he).mpr ak)
  let j := k-i
  have ij : i+j=k := Nat.add_sub_of_le ik
  let t (j : ℕ) := (j:ℝ)*ε
  obtain ⟨lo,hi⟩ := ceil_time ha he
  change a≤t i at lo
  change t i<a+ε at hi
  have tj : t i+t j=t k := by dsimp [t]; rw [←add_mul,←Nat.cast_add,ij]
  have addL (n : ℕ) : t (n+L)=t n+t L := by dsimp [t]; push_cast; ring
  have leK : t k≤b := by change t (k+L)≤b at endpt; rw [addL] at endpt; linarith [show 0≤t L by dsimp [t]; positivity]
  have it : t i∈Icc 0 T := ⟨ha.trans lo, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ik) he.le).trans (leK.trans hb)⟩
  have room : t (j+L)≤b-a := by change t (k+L)≤b at endpt; rw [addL] at endpt ⊢; linarith
  have jt : t j ∈ Icc 0 (b-a) := ⟨by dsimp [t]; positivity,by linarith⟩
  have old := law ε E p he eμ hE eM src entry i it.2
  let δ := Real.sqrt ε
  have d0 : 0<δ := Real.sqrt_pos.mpr he
  have d1 : δ≤1 := Real.sqrt_le_one.mpr e1
  have ed : ε≤δ := by nlinarith only [Real.sq_sqrt he.le,mul_le_mul_of_nonneg_left d1 d0.le]
  have dr := (Real.sqrt_le_sqrt er).trans_eq (Real.sqrt_sq (div_pos hr pp).le)
  have reach : P*δ≤r := by simpa [mul_comm] using (le_div_iff₀ pp).mp dr
  let p' := foot D ε p i
  have near : |t i-a|≤ε := by rw [abs_of_nonneg (sub_nonneg.mpr lo)]; linarith
  have dy := lip.norm_sub_le it start
  rw [Real.norm_eq_abs] at dy
  have base : ‖p'.1-Y a‖≤P*δ := (norm_sub_le_norm_sub_add_norm_sub _ (Y (t i)) _).trans
    ((add_le_add old.base (dy.trans (mul_le_mul_of_nonneg_left (near.trans ed) V.coe_nonneg))).trans_eq (add_mul ..).symm)
  have py : p'.1∈g.U := tube (mem_closedBall.mpr (by rw [dist_eq_norm]; exact base.trans reach))
  have stable := old.stable.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right V.coe_nonneg) he.le)
  have win := (localLaw ε p' he ec (D.chart.map_target old.inside) py (by simpa [Z] using base)
    stable ((le_div_iff₀ d0).mp old.lo) ((div_le_iff₀ d0).mp old.hi)).2 j L hL room
  refine ⟨a+t j,sub (time _ jt),by change |a+t j-t k|≤ε; rwa [←tj,add_sub_add_right_eq_sub,abs_sub_comm],?_⟩
  intro u w un wn
  have same : Rescale.moment D ε p' j L u w=Rescale.moment D ε p k L u w := by
    unfold Rescale.moment
    apply Finset.sum_congr rfl
    intro n _
    rw [show orbit D ε p' (j+n)=orbit D ε p (k+n) from
      (continued_orbit D ε p i (j+n) old.inside).trans (congrArg (orbit D ε p) (by omega))]
  exact same ▸ win u w un wn

#print axioms window_from_entrance
end EoS.R5.FermiCore.Patch

module
public import EoS.R5FermiPatchPrefix

/-! R5-04. Target: extend a uniform prefix through an overlapping chart.
Progress: enter at the ceiling of a fixed reference time, and compare the
drift gains in the two clocks. Next: iterate the extension on the finite
mesh and derive all covariance windows from its spatial bounds. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.Patch
open Flat (Vec Pt)
open Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
variable {m q d : ℕ}

theorem extend (hm : 1≤m) (D : Data m q d) (core : Cone.SplitCoreStatement)
    {Y : ℝ → Vec m} {T B M old u v width r : ℝ} (hT : 0≤T) (flow : Cone.Flow (asCone D) T Y)
    (hB : 0≤B) (prev : Through D Y old B M)
    (hu : 0≤u) (uo : u≤old) (ov : old≤v) (vt : v≤T) (gap : 0<width)
    (overlap : u=0 ∨ u+width≤old) (hr : 0<r) (g : Gauge D.flat)
    (tube : closedBall (Y u) r ⊆ g.U) (inG : MapsTo Y (Icc u v) g.U) :
    Through D Y v B M := by
  obtain ⟨A,μ₀,hA,hμ₀,oldLaw⟩ := prev
  obtain ⟨_,_,_,_,U,μ₂,_,hU,hμ₂,_,seed⟩ := Cone.Confinement.bounded_seed (asCone D) hT flow (M:=M) hB
  obtain ⟨V,_,_,lip,_⟩ := Cone.Covariance.flow_bounds _ hT flow
  obtain ⟨H,hH,upper,shift⟩ := gain_shift (rate_continuous D flow)
  let Z (s : ℝ) := Y (u+s)
  let P := A+V
  have ap : 0<A := zero_lt_one.trans_le hA
  have pp : 0<P := add_pos_of_pos_of_nonneg ap V.coe_nonneg
  have uv := uo.trans ov
  have time (s : ℝ) (hs : s∈Icc 0 (v-u)) : u+s∈Icc u v := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have I : Icc u v ⊆ Icc 0 T := Icc_subset_Icc hu vt
  have start : u∈Icc 0 T := ⟨hu,uv.trans vt⟩
  have gg (t : ℝ) (ht : t∈Icc 0 (v-u)) : gain D Z 0 t≤H := by
    rw [show gain D Z 0 t = gain D Y u (u+t) from shifted_gain ..]
    exact upper _ start _ (I (time _ ht))
  have small : 1/A≤A := (one_div_le_one_div_of_le zero_lt_one hA).trans (by simpa using hA)
  obtain ⟨J,μ₁,hJ,hμ₁,localLaw⟩ := Gauge.segment hm g core (sub_nonneg.mpr uv)
    (shifted_flow D flow hu vt) (fun s hs => inG (time s hs)) gg pp.le hA (one_div_pos.mpr ap) small
  let D₀ := J+A*H+U*H*(2*H)
  let C := max A (max (J+V) D₀)
  have ac : A≤C := le_max_left ..
  have jc : J≤C := (le_add_of_nonneg_right V.coe_nonneg).trans ((le_max_left ..).trans (le_max_right ..))
  have jvc : J+V≤C := (le_max_left ..).trans (le_max_right ..)
  have dc : D₀≤C := (le_max_right ..).trans (le_max_right ..)
  have rsmall := div_pos hr pp
  let μ := min (min μ₀ (min μ₁ μ₂)) (min 1 (min width ((r/P)^2)))
  refine ⟨C,μ,hA.trans ac,by positivity,?_⟩
  intro ε E p he sm hE eM src entry k hk
  obtain ⟨pμ,pδ⟩ := le_min_iff.mp sm
  obtain ⟨μ0,sμ⟩ := le_min_iff.mp pμ
  obtain ⟨μ1,μ2⟩ := le_min_iff.mp sμ
  obtain ⟨e1,ewidthr⟩ := le_min_iff.mp pδ
  obtain ⟨ewidth,er⟩ := le_min_iff.mp ewidthr
  have oldK (j : ℕ) (hj : (j:ℝ)*ε≤old) := oldLaw ε E p he μ0 hE eM src entry j hj
  by_cases earlier : (k:ℝ)*ε≤old
  · exact (oldK k earlier).mono ap ac he.le
  let i := ⌈u/ε⌉₊
  let t (j : ℕ) := (j:ℝ)*ε
  obtain ⟨ceilLo,ceilHi⟩ := ceil_time hu he
  change u≤t i at ceilLo
  change t i<u+ε at ceilHi
  have io : t i≤old := by
    rcases overlap with zero|off
    · simpa [i,t,zero] using uo
    · linarith
  have ik : i≤k := by
    have right : (i:ℝ)*ε ≤ (k:ℝ)*ε := io.trans (le_of_not_ge earlier)
    exact_mod_cast (le_of_mul_le_mul_right right he)
  let j := k-i
  have ij : i+j=k := Nat.add_sub_of_le ik
  have tj : t i+t j=t k := by dsimp [t]; rw [←add_mul,←Nat.cast_add,ij]
  have tj' : t j ∈ Icc 0 (v-u) := ⟨by dsimp [t]; positivity,by change t k≤v at hk; linarith⟩
  let δ := Real.sqrt ε
  have δp : 0<δ := Real.sqrt_pos.mpr he
  have δ1 : δ≤1 := Real.sqrt_le_one.mpr e1
  have ed : ε≤δ := by nlinarith only [Real.sq_sqrt he.le,mul_le_mul_of_nonneg_left δ1 δp.le]
  have dsmall := (Real.sqrt_le_sqrt er).trans_eq (Real.sqrt_sq rsmall.le)
  have pr : P*δ≤r := by simpa [mul_comm] using (le_div_iff₀ pp).mp dsmall
  let p' := foot D ε p i
  have oldP := oldK i io
  have ti : t i∈Icc 0 T := ⟨hu.trans ceilLo,io.trans (ov.trans vt)⟩
  have m1 : |t i-u|≤ε := by rw [abs_of_nonneg (sub_nonneg.mpr ceilLo)]; linarith
  have dy := lip.norm_sub_le ti start
  rw [Real.norm_eq_abs] at dy
  have b0 : ‖p'.1-Y u‖≤P*δ := by
    have step := dy.trans (mul_le_mul_of_nonneg_left (m1.trans ed) V.coe_nonneg)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Y (t i)) _).trans
      ((add_le_add oldP.base step).trans_eq (add_mul ..).symm)
  have py : p'.1∈g.U := tube (mem_closedBall.mpr (by rw [dist_eq_norm]; exact b0.trans pr))
  have s0 : ‖Flat.perp D.flat p'.1 p'.2‖≤P*ε :=
    oldP.stable.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right V.coe_nonneg) he.le)
  have b0' : ‖p'.1-Z 0‖≤P*δ := by simpa [Z] using b0
  have inSrc : p'∈D.chart.source := D.chart.map_target oldP.inside
  have l := (le_div_iff₀ δp).mp oldP.lo
  have b := (div_le_iff₀ δp).mp oldP.hi
  have seg := (localLaw ε p' he μ1 inSrc py b0' s0 l b).1 j tj'.2
  obtain ⟨inT,base,normal,stable,l,u',err⟩ := seg
  have same := (continued_orbit D ε p i j oldP.inside).trans (congrArg (orbit D ε p) ij)
  change orbit D ε p' j=orbit D ε p k at same
  rw [same] at inT base normal stable l u' err
  have tk : t k∈Icc 0 T := ⟨by dsimp [t]; positivity,hk.trans vt⟩
  have ts := I (time (t j) tj')
  have m2 : |u+t j-t k|≤ε := by rwa [←tj,add_sub_add_right_eq_sub,abs_sub_comm]
  have dy' := lip.norm_sub_le ts tk
  rw [Real.norm_eq_abs] at dy'
  have move := dy'.trans (mul_le_mul_of_nonneg_left (m2.trans ed) V.coe_nonneg)
  have baseK : ‖(foot D ε p k).1-Y (t k)‖≤(J+V)*δ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (Y (u+t j)) _).trans ((add_le_add base move).trans_eq (add_mul ..).symm)
  have zz : (0:ℝ)∈Icc 0 T := left_mem_Icc.mpr hT
  have cap := (seed ε E p he μ2 hE eM entry).2.2
  have g0 : |gain D Y 0 (t i)|≤H := (abs_of_pos (Real.exp_pos _)).le.trans (upper 0 zz _ ti)
  have g1 : |gain D Y u (u+t j)|≤H := (abs_of_pos (Real.exp_pos _)).le.trans (upper _ start _ ts)
  have gdiff : |gain D Y u (u+t j)-gain D Y (t i) (t k)|≤(2*H)*δ := by
    have g := shift _ start _ ts _ ti _ tk
    rw [abs_sub_comm u (t i)] at g
    exact g.trans ((mul_le_mul_of_nonneg_left (add_le_add (m1.trans ed) (m2.trans ed)) hH.le).trans_eq (by ring))
  change |Cone.action (asCone D) ε (foot D ε p k) - Cone.action (asCone D) ε p'*gain D Z 0 (t j)| ≤ J*δ at err
  rw [show gain D Z 0 (t j)=gain D Y u (u+t j) from shifted_gain ..] at err
  have final := join_drift hH.le (by linarith : 0≤U) oldP.drift err cap g0 g1 gdiff (split_gain D flow ti tk)
  refine ⟨inT,baseK.trans (mul_le_mul_of_nonneg_right jvc δp.le),
    normal.trans (mul_le_mul_of_nonneg_right jc δp.le),stable.trans (mul_le_mul_of_nonneg_right jc he.le),
    (one_div_le_one_div_of_le (zero_lt_one.trans_le hJ) jc).trans l,u'.trans jc,
    final.trans (mul_le_mul_of_nonneg_right dc δp.le)⟩

#print axioms extend
end EoS.R5.FermiCore.Patch

module
public import EoS.R5ConeFrozenTangentPair
public import EoS.R5ConeCovarianceFlow

/- Goal: quantify one step of sharpness to use the intermediate momentum
in the paired log recursion. Progress: control the raw-to-corrected squared
amplitude at both small and nonzero amplitudes. Next: sum the log source. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone
open Flat (Vec Pt)
open Set Critical
variable {m q : ℕ}

theorem momentum_step {mode : FiberBound} (D : Cone.Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A B : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ δ (p : Pt m q) k, 0<δ → δ≤μ →
      ‖Flat.perp D.flat p.1 p.2‖ ≤ B*δ^2 →
      let z (j : ℕ) := (step D (δ^2))^[j] p
      (∀ j ≤ k+1, (z j).1 ∈ S ∧ ‖(z j).2‖ ≤ A*δ ∧ |D.flat.s (z j).1-2| ≤ A*δ) →
      let y := (z k).1
      let n := (z (k+1)).1
      let q := (phaseValue D.flat δ (z k))^2
      let u := phaseSharp D.flat δ y
      let un := phaseSharp D.flat δ n
      let a (j : ℕ) := inner ℝ (D.flat.v (z j).1) (z j).2
      ‖n-y‖ ≤ C*δ^2 ∧ |un-u| ≤ C*δ ∧ |(a k)^2-δ^2*q| ≤ C*δ^3 ∧
        |(a (k+1))^2-(a k)^2| ≤ C*δ^3 ∧
        |un-u-δ*(Robust.b (reference D) y-(Robust.slope (reference D) y)^2*q/2)| ≤ C*δ^2 := by
  obtain ⟨H,d,_,_,hd,slab⟩ := actual_stable_prefix D adm hs sub (B:=B) hA
  let R := max A H
  have ar : A ≤ R := le_max_left ..
  have r0 := hA.trans ar
  obtain ⟨J,c,hJ,hc,move⟩ := Slaving.actual_expansion D adm hs sub r0
  obtain ⟨F,b,hF,hb,square⟩ := Slaving.square_step D adm hs sub r0
  obtain ⟨G,μ,hG,hμ,law⟩ := sharp_increment D adm hs sub r0
  obtain ⟨I,v,hI,hv,intense⟩ := intensity_prefix D adm hs sub (B:=B) hA
  obtain ⟨M,hM,box⟩ := phase_box D.flat hs sub hA
  obtain ⟨N,slip,_,base,_⟩ := Covariance.coefficient_bounds D hs sub
  obtain ⟨U,uBound⟩ := hs.bddAbove_image base.continuousOn
  let V := max 1 U
  have hV : 0<V := zero_lt_one.trans_le (le_max_left ..)
  let W := F+I+2*A*M^2
  have hW : 0<W := by dsimp [W]; positivity
  let C := J+N*J+W+F+G+V*W
  have n0 : 0 ≤ (N:ℝ)*J := mul_nonneg N.coe_nonneg hJ.le
  have vw : 0 ≤ V*W := mul_nonneg hV.le hW.le
  have jC : J ≤ C := by dsimp [C]; linarith
  have nC : (N:ℝ)*J ≤ C := by dsimp [C]; linarith
  have wC : W ≤ C := by dsimp [C]; linarith
  have fC : F ≤ C := by dsimp [C]; linarith
  have gC : G+V*W ≤ C := by dsimp [C]; linarith
  refine ⟨C,min (min d c) (min b (min μ (min v 1))),hJ.trans_le jC,by positivity,?_⟩
  intro δ p k dp dt entry z path y n q u un a
  obtain ⟨left,right⟩ := le_min_iff.mp dt
  obtain ⟨dd,dc⟩ := le_min_iff.mp left
  obtain ⟨db,du⟩ := le_min_iff.mp right
  obtain ⟨dμ,dv1⟩ := le_min_iff.mp du
  obtain ⟨dv,d1⟩ := le_min_iff.mp dv1
  have hk := Nat.le_succ k
  obtain ⟨hy,nx,sh⟩ := path k hk
  obtain ⟨hz,nn,_⟩ := path (k+1) le_rfl
  have eqn : z (k+1)=step D (δ^2) (z k) := Function.iterate_succ_apply' ..
  have wr := slab δ p k dp.le dd entry (fun j hj => ⟨(path j (hj.le.trans hk)).1,(path j (hj.le.trans hk)).2.1⟩)
  have st := wr.trans (mul_le_mul_of_nonneg_right (show H ≤ R from le_max_right ..) (sq_nonneg δ))
  have xr := nx.trans (mul_le_mul_of_nonneg_right ar dp.le)
  have dy := (move δ y (z k).2 dp dc hy xr st).1
  change ‖(step D (δ^2) (z k)).1-y‖ ≤ J*δ^2 at dy
  rw [←eqn] at dy
  have ss := square δ y (z k).2 dp db hy xr st (sh.trans (mul_le_mul_of_nonneg_right ar dp.le))
  change (step D (δ^2) (z k)).1 ∈ S → _ at ss
  rw [←eqn] at ss
  have sq : |(a (k+1))^2-(a k)^2| ≤ F*δ^3 := ss hz (nn.trans (mul_le_mul_of_nonneg_right ar dp.le))
  have ds := (slip.norm_sub_le hz hy).trans (mul_le_mul_of_nonneg_left dy N.coe_nonneg)
  rw [Real.norm_eq_abs] at ds
  have ud : un-u=(D.flat.s n-D.flat.s y)/δ := by dsimp only [un,u,phaseSharp]; ring
  have pp : |un-u| ≤ C*δ := by
    rw [ud,abs_div,abs_of_pos dp,div_le_iff₀ dp]
    nlinarith only [ds,mul_le_mul_of_nonneg_right nC (sq_nonneg δ)]
  have it := intense δ p k dp dv entry path
  change |(a k)^2+(a (k+1))^2-2*δ^2*(1+δ*u)*q| ≤ _ at it
  obtain ⟨xb,ub⟩ := box δ (z k) dp d1 hy nx sh
  have qb : q ≤ M^2 := by simpa [q] using pow_le_pow_left₀ (abs_nonneg _) xb 2
  have q0 : 0≤q := sq_nonneg _
  have small : |(a k)^2-δ^2*q| ≤ W*δ^3 := by
    have eq1 : 2*((a k)^2-δ^2*q)= ((a k)^2+(a (k+1))^2-2*δ^2*(1+δ*u)*q)-
      ((a (k+1))^2-(a k)^2)+2*δ^3*u*q := by ring
    have tri := abs_add_le (((a k)^2+(a (k+1))^2-2*δ^2*(1+δ*u)*q)-((a (k+1))^2-(a k)^2)) (2*δ^3*u*q)
    rw [←eq1,abs_mul 2 _,abs_mul (2*δ^3*u) q,abs_mul (2*δ^3) u,abs_of_nonneg (by positivity : 0 ≤ 2*δ^3),
      abs_of_nonneg q0,abs_of_pos (by norm_num : (0:ℝ)<2)] at tri
    have tmp := (abs_sub ..).trans (add_le_add it sq)
    have uq := mul_le_mul ub qb q0 hA
    dsimp [W]
    nlinarith only [tri,tmp,mul_le_mul_of_nonneg_right d1 (show 0≤I*δ^3 by positivity),
      mul_le_mul_of_nonneg_left uq (pow_nonneg dp.le 3),mul_nonneg hF.le (pow_nonneg dp.le 3),
      mul_nonneg (show 0≤I by linarith) (pow_nonneg dp.le 3),mul_nonneg (mul_nonneg hA (sq_nonneg M)) (pow_nonneg dp.le 3)]
  refine ⟨dy.trans (mul_le_mul_of_nonneg_right jC (sq_nonneg δ)),pp,
    small.trans (mul_le_mul_of_nonneg_right wC (pow_nonneg dp.le 3)),
    sq.trans (mul_le_mul_of_nonneg_right fC (pow_nonneg dp.le 3)),?_⟩
  let aw := a k/δ
  let w := (δ^2)⁻¹ • Flat.perp D.flat y (z k).2
  have ab : |aw| ≤ R := by
    rw [show |aw|=|a k|/δ by simp [aw,abs_div,abs_of_pos dp],div_le_iff₀ dp]
    exact (abs_real_inner_le_norm ..).trans (by simpa [D.flat.unit (z k).1 (sub hy)] using xr)
  have wb : ‖w‖ ≤ R := by
    rw [show ‖w‖=‖Flat.perp D.flat y (z k).2‖/δ^2 by simp [w,norm_smul,div_eq_inv_mul]]
    exact (div_le_iff₀ (sq_pos_of_pos dp)).mpr st
  have ax : δ*aw=a k := by dsimp [aw]; field_simp
  have rep : δ • (aw • D.flat.v y)+δ^2 • w=(z k).2 := by
    rw [smul_smul,ax,show δ^2 • w=Flat.perp D.flat y (z k).2 by simp [w,smul_smul,dp.ne']]
    dsimp only [a,Flat.perp,y]; abel
  have kick := (law δ y aw w dp.le dμ hy ab wb).2
  rw [rep,ax] at kick
  change |D.flat.s (step D (δ^2) (z k)).1-D.flat.s y-_+(a k)^2*_/2| ≤ _ at kick
  rw [←eqn] at kick
  let g := Robust.b (reference D) y
  let s := (Robust.slope (reference D) y)^2
  have vs : |s| ≤ V := by
    rw [abs_of_nonneg (show 0≤s from sq_nonneg _)]
    exact (uBound (mem_image_of_mem _ hy)).trans (le_max_right ..)
  have eq2 : un-u-δ*(g-s*q/2)=((D.flat.s n-D.flat.s y-δ^2*g+(a k)^2*s/2)-((a k)^2-δ^2*q)*s/2)/δ := by
    rw [ud]; field_simp [dp.ne']; ring
  rw [eq2,abs_div,abs_of_pos dp,div_le_iff₀ dp]
  apply (abs_sub ..).trans
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have mult := mul_le_mul small vs (abs_nonneg _) (by positivity)
  have extra := mul_nonneg (mul_nonneg hV.le hW.le) (pow_nonneg dp.le 3)
  nlinarith only [kick,mult,extra,mul_le_mul_of_nonneg_right gC (pow_nonneg dp.le 3)]

#print axioms momentum_step
end EoS.R5.Cone

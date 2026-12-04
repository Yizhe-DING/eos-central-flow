module
public import EoS.R5ConeProjectedStep
public import EoS.R5ConeInvariance
public import EoS.R5FlatColdEnergy

/-! Goal: actual position tracking on a controlled prefix. Progress: compare
the projected physical iterate and the reference solution. Next: joint
bootstrap with the action cap. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Position
open Flat (Vec Pt)
open Set
variable {m q : ℕ}

private theorem reference_euler (D : Data m q) {K : Set (Vec m)} {T : ℝ} {Y : ℝ → Vec m}
    (flow : Flow D T Y) (inK : ∀ t∈Icc 0 T, Y t∈K)
    {L V : NNReal} (vel : LipschitzOnWith L (Robust.flowField (reference D)) K)
    (speed : LipschitzOnWith V Y (Icc 0 T)) {t ε : ℝ}
    (ht : 0≤t) (he : 0≤ε) (hend : t+ε≤T) :
    ‖Y (t+ε)-Y t-ε • Robust.flowField (reference D) (Y t)‖ ≤ (L:ℝ)*V*ε^2 := by
  let F := Robust.flowField (reference D)
  let A (u : ℝ) := Y u-(u-t) • F (Y t)
  let I := Icc t (t+ε)
  have incl : I ⊆ Icc 0 T := Icc_subset_Icc ht hend
  have tI : t∈I := left_mem_Icc.mpr (by linarith)
  have eI : t+ε∈I := right_mem_Icc.mpr (by linarith)
  have der (u : ℝ) (hu : u∈I) : HasDerivWithinAt A (F (Y u)-F (Y t)) I u := by
    have d := ((flow u (incl hu)).2.2.2.2.mono incl).sub
      ((((hasDerivAt_id u).sub_const t).smul_const (F (Y t))).hasDerivWithinAt (s:=I))
    simpa [A,F,Pi.sub_def] using d
  have bound (u : ℝ) (hu : u∈I) : ‖F (Y u)-F (Y t)‖ ≤ (L:ℝ)*V*ε := by
    have d := speed.norm_sub_le (incl hu) (incl tI)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.1)] at d
    calc _ ≤ (L:ℝ)*‖Y u-Y t‖ := vel.norm_sub_le (inK u (incl hu)) (inK t (incl tI))
         _ ≤ (L:ℝ)*((V:ℝ)*(u-t)) := mul_le_mul_of_nonneg_left d L.coe_nonneg
         _ ≤ _ := by rw [←mul_assoc]; gcongr; linarith [hu.2]
  have h := (convex_Icc t (t+ε)).norm_image_sub_le_of_norm_hasDerivWithin_le der bound tI eI
  simp only [A,add_sub_cancel_left,sub_self,zero_smul,sub_zero,Real.norm_eq_abs,abs_of_nonneg he] at h
  change ‖Y (t+ε)-Y t-ε • F (Y t)‖ ≤ _
  rw [sub_right_comm]
  exact h.trans_eq (by ring)

/-- The regular base tube and the two scaled size bounds are assumed only
on the given prefix. The initial stable displacement can have arbitrary
direction and a separate bound. -/
theorem prefix_position {mode : FiberBound} (D : Data m q) (adm : AdmissibleFor mode D.flat D.remainder)
    {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ Confinement.regular D)
    {T : ℝ} {Y : ℝ → Vec m} (hT : 0≤T) (flow : Flow D T Y) (inK : ∀ t∈Icc 0 T, Y t∈K)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ δ (p : Pt m q) (k : ℕ), 0<δ → δ≤μ → (k:ℝ)*δ^2≤T →
      ‖p.1-Y 0‖≤B*δ → ‖Flat.perp D.flat p.1 p.2‖≤B*δ^2 →
      let z (j : ℕ) := (step D (δ^2))^[j] p
      (∀ j ≤ k, (z j).1∈K ∧ ‖(z j).2‖≤A*δ ∧ |D.flat.s (z j).1-2|≤A*δ) →
      ‖(z k).1-Y (k*δ^2)‖ ≤ C*δ := by
  obtain ⟨S,μ,_,hS,hμ,slab⟩ := actual_stable_prefix D adm hk (fun y hy => (sub hy).1) (B:=B) hA
  let R := max A S
  have ar : A≤R := le_max_left ..
  obtain ⟨P,b,hP,hb,loc⟩ := projected_step D adm hk sub (hA.trans ar)
  obtain ⟨L,M,hM,_,vel,bound⟩ := field_bounds D hk sub
  obtain ⟨V,_,_,speed,_⟩ := Covariance.flow_bounds D hT flow
  let N := (L:ℝ)+(L:ℝ)*(A*M)+P+(L:ℝ)*V+1
  have n0 : 0≤N := by dsimp [N]; positivity
  let C := Real.exp (T*N)*(B+A*M+1)+A*M
  refine ⟨C,min 1 (min μ b),by dsimp [C]; positivity,by positivity,?_⟩
  intro δ p k hd ht endTime start entry z path
  have d1 := (le_min_iff.mp ht).1
  let y (j : ℕ) := (z j).1
  let t (j : ℕ) := (j:ℝ)*δ^2
  let d (j : ℕ) := ‖corrected D (y j)-Y (t j)‖+δ
  have time (j : ℕ) (hj : j≤k) : t j∈Icc 0 T :=
    ⟨by dsimp [t]; positivity,(mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (sq_nonneg _)).trans endTime⟩
  have delta (j : ℕ) : t (j+1)=t j+δ^2 := by simp [t,add_mul]
  have err (j : ℕ) (hj : j≤k) : ‖y j-corrected D (y j)‖ ≤ (A*M)*δ := by
    simp only [corrected,sub_sub_cancel,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (path j hj).2.2 (bound _ (path j hj).1) (norm_nonneg _) (mul_nonneg hA hd.le)).trans_eq (by ring)
  have dist (j : ℕ) (hj : j≤k) : ‖y j-Y (t j)‖ ≤ ‖corrected D (y j)-Y (t j)‖+(A*M)*δ :=
    (norm_sub_le_norm_sub_add_norm_sub (y j) (corrected D (y j)) (Y (t j))).trans
      ((add_le_add (err j hj) le_rfl).trans_eq (add_comm ..))
  have advance (j : ℕ) (hj : j<k) : d (j+1) ≤ (1+δ^2*N)*d j := by
    have h₁ := path j hj.le
    have h₂ := path (j+1) hj
    have stable := slab δ p j hd.le (le_min_iff.mp (le_min_iff.mp ht).2).1 entry
      (fun i hi => ⟨(path i (by omega)).1,(path i (by omega)).2.1⟩)
    have upd : z (j+1) = step D (δ^2) (z j) := Function.iterate_succ_apply' ..
    have localStep := loc δ (y j) (z j).2 hd (le_min_iff.mp (le_min_iff.mp ht).2).2 h₁.1
      (h₁.2.1.trans (mul_le_mul_of_nonneg_right ar hd.le))
      (stable.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))
    change (step D (δ^2) (z j)).1∈K → _ at localStep
    rw [←upd] at localStep
    have m := localStep h₂.1 (h₂.2.2.trans (mul_le_mul_of_nonneg_right ar hd.le))
    have v := reference_euler D flow inK vel speed (time j hj.le).1 (sq_nonneg δ)
      (by rw [←delta]; exact (time (j+1) hj).2)
    rw [←delta] at v
    let F := Robust.flowField (reference D)
    let e := corrected D (y (j+1))-corrected D (y j)-δ^2 • F (y j)
    let f := Y (t (j+1))-Y (t j)-δ^2 • F (Y (t j))
    have eq : corrected D (y (j+1))-Y (t (j+1)) = (corrected D (y j)-Y (t j))+
        δ^2 • (F (y j)-F (Y (t j)))+e-f := by dsimp only [e,f]; rw [smul_sub]; abel
    have tri := (norm_sub_le ((corrected D (y j)-Y (t j))+δ^2 • (F (y j)-F (Y (t j)))+e) f).trans
      (add_le_add ((norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)) le_rfl)
    rw [←eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg δ)] at tri
    change ‖e‖ ≤ P*δ^3 at m
    change ‖f‖ ≤ (L:ℝ)*V*(δ^2)^2 at v
    have bF := (vel.norm_sub_le h₁.1 (inK _ (time j hj.le))).trans
      (mul_le_mul_of_nonneg_left (dist j hj.le) L.coe_nonneg)
    change ‖F (y j)-F (Y (t j))‖ ≤ _ at bF
    let E := ‖corrected D (y j)-Y (t j)‖
    have e0 : 0≤E := norm_nonneg _
    have noise : 0≤(L:ℝ)*(A*M)+P+(L:ℝ)*V+1 := by positivity
    have small : δ^4 ≤ δ^3 := by nlinarith only [mul_le_mul_of_nonneg_left d1 (pow_nonneg hd.le 3)]
    dsimp only [d,N]
    change _ ≤ (1+δ^2*((L:ℝ)+(L:ℝ)*(A*M)+P+(L:ℝ)*V+1))*(E+δ)
    change ‖corrected D (y (j+1))-Y (t (j+1))‖ ≤ E+δ^2*‖F (y j)-F (Y (t j))‖+‖e‖+‖f‖ at tri
    change ‖F (y j)-F (Y (t j))‖ ≤ (L:ℝ)*(E+(A*M)*δ) at bF
    nlinarith only [tri,m,v,mul_le_mul_of_nonneg_left bF (sq_nonneg δ),
      mul_le_mul_of_nonneg_left small (mul_nonneg L.coe_nonneg V.coe_nonneg),
      mul_nonneg (mul_nonneg (sq_nonneg δ) noise) e0,
      mul_nonneg (pow_nonneg hd.le 3) (show 0≤(L:ℝ)+1 by positivity)]
  have dstart : d 0 ≤ (B+A*M+1)*δ := by
    have g := norm_sub_le_norm_sub_add_norm_sub (corrected D (y 0)) (y 0) (Y (t 0))
    rw [norm_sub_rev (corrected D _) (y 0)] at g
    have initial : ‖y 0-Y (t 0)‖≤B*δ := by simpa [y,z,t] using start
    dsimp only [d]; linarith only [g,initial,err 0 (Nat.zero_le _)]
  have cmp := Flat.Cold.weighted_growth d (fun _ => δ^2*N) k (by dsimp [d]; positivity)
    (fun _ _ => mul_nonneg (sq_nonneg _) n0) advance
  have tN : (k:ℝ)*(δ^2*N) ≤ T*N := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right endTime n0
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at cmp
  have upper := cmp.trans (mul_le_mul (Real.exp_le_exp.mpr tN) dstart
    (by dsimp [d]; positivity) (Real.exp_pos _).le)
  have final := dist k le_rfl
  change ‖y k-Y (t k)‖ ≤ C*δ
  dsimp only [d] at upper
  dsimp only [C]
  nlinarith only [final,upper,hd.le]

#print axioms prefix_position
end EoS.R5.Cone.Position

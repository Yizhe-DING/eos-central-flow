module

public import EoS.R3KrylovStatement

@[expose] public section
noncomputable section
namespace EoS.R3.Krylov
open Finset Matrix
variable {r : ℕ}

private def variation (M B : Mat r) :=
  ∑ j, (M.updateCol j (fun i => B i j)).det

private theorem det_hasDeriv {G : ℝ → Mat r} {B : Mat r} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => G s i j) (B i j) t) :
    HasDerivAt (fun s => (G s).det) (variation (G t) B) t := by
  classical
  have one (σ : Equiv.Perm (Fin r)) := HasDerivAt.fun_finsetProd (u:=univ)
    (fun j (_ : j ∈ univ) => h (σ j) j)
  have der := HasDerivAt.fun_sum (u:=univ)
    (fun σ (_ : σ ∈ univ) => (one σ).const_mul ((Equiv.Perm.sign σ : ℤˣ) : ℝ))
  convert der using 1
  · funext s; exact Matrix.det_apply' _
  · unfold variation
    simp_rw [Matrix.det_apply',Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Matrix.updateCol_self]
    simp only [smul_eq_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Matrix.updateCol_apply,ite_eq_right_iff.mpr (fun z => False.elim ((mem_erase.mp hj).1 z))]

private theorem left_variation (M U : Mat r) : variation M (U*M) = U.trace*M.det := by
  let L (s : ℝ) : Mat r := 1+s • U
  have hL (i j : Fin r) : HasDerivAt (fun s => L s i j) (U i j) 0 := by
    simpa [L] using ((hasDerivAt_id (0:ℝ)).mul_const (U i j)).const_add ((1:Mat r) i j)
  have hL0 : L 0=1 := by simp [L]
  have tr : variation (1:Mat r) U = U.trace := by
    apply sum_congr rfl
    intro j _
    have alt : (fun k => U k j) = fun k => ∑ i, (U i j) • (1:Mat r) k i := by
      ext k; simp [Matrix.one_apply]
    rw [alt,Matrix.det_updateCol_sum]; simp
  have d := det_hasDeriv hL
  rw [hL0,tr] at d
  have g (i j : Fin r) : HasDerivAt (fun s => (L s * M) i j) ((U*M) i j) 0 := by
    simpa [L,add_mul,smul_mul_assoc] using
      ((hasDerivAt_id (0:ℝ)).mul_const ((U*M) i j)).const_add (M i j)
  have d' := det_hasDeriv g
  simp only [hL0,one_mul] at d'
  exact d'.unique (by simpa only [Matrix.det_mul] using d.mul_const M.det)

private def lower (a : Vec r) (U : Mat r) (j : ℕ) :=
  Submodule.span ℝ {v : Vec r | ∃ i < j, vector a U i = v}

private theorem lower_mul {a : Vec r} {U : Mat r} {j : ℕ} {v : Vec r}
    (hv : v ∈ lower a U j) : U.mulVec v ∈ lower a U (j+1) := by
  apply Submodule.span_induction (p:=fun x _ => U.mulVec x ∈ lower a U (j+1)) _ _ _ _ hv
  · rintro _ ⟨i,hi,rfl⟩
    exact Submodule.subset_span ⟨i+1,by omega,rfl⟩
  · simp
  · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
  · intro s x _ hx; rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx

def scalarDrive (θ : ℝ) (a : Vec r) (i j : Fin r) :=
  (if i=j then θ else 0)-a i*a j

private theorem derivative_column {a : ℝ → Vec r} {U : ℝ → Mat r} (θ : ℝ) (t : ℝ)
    (da : ∀ i, HasDerivAt (fun s => a s i) ((U t).mulVec (a t) i) t)
    (dU : ∀ i j, HasDerivAt (fun s => U s i j) (scalarDrive θ (a t) i j) t) (j : ℕ) :
    ∃ b ∈ lower (a t) (U t) j, ∀ i,
    HasDerivAt (fun s => vector (a s) (U s) j i)
      ((U t).mulVec (vector (a t) (U t) j) i + b i) t := by
  induction j with
  | zero =>
    exact ⟨0,Submodule.zero_mem _,fun i => by simpa [vector] using da i⟩
  | succ j ih =>
    obtain ⟨b,hb,db⟩ := ih
    let v := vector (a t) (U t) j
    let n := ∑ i, a t i*v i
    let b' := θ • v - n • a t + (U t).mulVec b
    have hv : v ∈ lower (a t) (U t) (j+1) := Submodule.subset_span ⟨j,by omega,rfl⟩
    have ha : a t ∈ lower (a t) (U t) (j+1) := Submodule.subset_span ⟨0,by omega,rfl⟩
    refine ⟨b',((lower _ _ _).sub_mem ((lower _ _ _).smul_mem _ hv)
      ((lower _ _ _).smul_mem _ ha)) |> fun h => (lower _ _ _).add_mem h (lower_mul hb),?_⟩
    intro i
    have deriv := HasDerivAt.fun_sum (u:=univ)
      (fun k (_ : k ∈ univ) => (dU i k).mul (db k))
    convert deriv using 1
    · rfl
    change (∑ k, U t i k*((U t).mulVec v k)) + b' i =
      ∑ k, (scalarDrive θ (a t) i k*v k + U t i k*((U t).mulVec v k+b k))
    simp only [b',Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
      scalarDrive,sub_mul,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,ite_mul,zero_mul]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    dsimp only [n]
    simp_rw [mul_assoc (a t i)]
    rw [← Finset.mul_sum]
    ring

private theorem lower_det {a : Vec r} {U : Mat r} {j : Fin r} {x : Vec r}
    (hx : x ∈ lower a U j.val) : ((frame a U).updateCol j x).det = 0 := by
  apply Submodule.span_induction (p:=fun y _ => ((frame a U).updateCol j y).det=0) _ _ _ _ hx
  · rintro _ ⟨i,hi,rfl⟩
    let k : Fin r := ⟨i,lt_trans hi j.isLt⟩
    exact Matrix.det_updateCol_eq_zero (M:=frame a U) (i:=k) (j:=j) (by intro eq; exact (Nat.ne_of_lt hi) (congrArg Fin.val eq))
  · exact Matrix.det_eq_zero_of_column_eq_zero j (by simp)
  · intro x y _ _ hx hy; rw [Matrix.det_updateCol_add,hx,hy,zero_add]
  · intro s x _ hx; rw [Matrix.det_updateCol_smul,hx,mul_zero]

theorem scalar_determinant {a : ℝ → Vec r} {U : ℝ → Mat r} (θ t : ℝ)
    (da : ∀ i, HasDerivAt (fun s => a s i) ((U t).mulVec (a t) i) t)
    (dU : ∀ i j, HasDerivAt (fun s => U s i j) (scalarDrive θ (a t) i j) t) :
    HasDerivAt (fun s => W (a s) (U s)) ((U t).trace*W (a t) (U t)) t := by
  classical
  choose b hb deriv using derivative_column θ t da dU
  let M := frame (a t) (U t)
  let B : Mat r := fun i j => (U t * M) i j+b j.val i
  have dt := det_hasDeriv (G:=fun s => frame (a s) (U s)) (B:=B) (t:=t) (fun i j => deriv j.val i)
  change HasDerivAt _ (variation M B) _ at dt
  have eq : variation M B = variation M (U t*M) := by
    apply sum_congr rfl
    intro j _
    change (M.updateCol j ((fun i => (U t*M) i j) + b j.val)).det = _
    rw [Matrix.det_updateCol_add,lower_det (hb j.val),add_zero]
  rwa [eq,left_variation] at dt

theorem determinant_law : DeterminantStatement := fun _ _ _ sol t =>
  scalar_determinant 2 t (sol t).2.1 (sol t).2.2

theorem scalar_energy {a : ℝ → Vec r} {U : ℝ → Mat r} (θ t : ℝ)
    (da : ∀ i, HasDerivAt (fun s => a s i) ((U t).mulVec (a t) i) t)
    (dU : ∀ i j, HasDerivAt (fun s => U s i j) (scalarDrive θ (a t) i j) t) :
    HasDerivAt (fun s => energy (a s) (U s)) (θ*(U t).trace) t := by
  have d := ((HasDerivAt.fun_sum (u:=univ)
    (fun i (_ : i ∈ univ) => (da i).pow 2)).add
    (HasDerivAt.fun_sum (u:=univ) (fun i (_ : i ∈ univ) => HasDerivAt.fun_sum (u:=univ)
      (fun j (_ : j ∈ univ) => (dU i j).pow 2)))).div_const 2
  convert d using 1
  · rfl
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,scalarDrive,Matrix.mulVec,dotProduct,mul_sub,
    mul_ite,mul_zero,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp_rw [Finset.mul_sum]
  have eq (i j : Fin r) : 2*a t i*(U t i j*a t j) = 2*U t i j*(a t i*a t j) := by ring
  simp_rw [eq]
  simp [Matrix.trace,Finset.mul_sum]
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).2
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros; ring

theorem energy_law : EnergyStatement := fun _ _ _ sol t =>
  scalar_energy 2 t (sol t).2.1 (sol t).2.2

theorem signed_conserved {a : ℝ → Vec r} {U : ℝ → Mat r} (sol : Solves a U) (t : ℝ) :
    W (a t) (U t)*Real.exp (-energy (a t) (U t)/2) =
      W (a 0) (U 0)*Real.exp (-energy (a 0) (U 0)/2) := by
  let f (s : ℝ) := W (a s) (U s)*Real.exp (-energy (a s) (U s)/2)
  have dz (s : ℝ) : HasDerivAt f 0 s := by
    have d := (determinant_law r a U sol s).mul (((energy_law r a U sol s).neg.div_const 2).exp)
    convert d using 1
    dsimp; ring
  exact is_const_of_deriv_eq_zero (fun s => (dz s).differentiableAt) (fun s => (dz s).deriv) t 0

theorem conservation : ConservationStatement := by
  intro r a U sol h0 t
  have eq := signed_conserved sol t
  have nz : W (a t) (U t) ≠ 0 := by
    intro h
    rw [h,zero_mul] at eq
    exact (mul_ne_zero h0 (Real.exp_pos _).ne') eq.symm
  have hlog := congrArg Real.log eq
  rw [Real.log_mul nz (Real.exp_pos _).ne',Real.log_mul h0 (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp] at hlog
  refine ⟨nz,?_⟩
  simp only [integral,Real.log_abs]
  linarith

theorem rank_one_witness : RankOneWitnessStatement := by
  let a : ℝ → Vec 1 := fun _ _ => Real.sqrt 2
  let U : ℝ → Mat 1 := fun _ => 0
  refine ⟨a,U,fun t => ⟨?_,?_,?_⟩,?_⟩
  · exact Matrix.isSymm_zero
  · intro i
    simpa [U,a] using hasDerivAt_const t (Real.sqrt 2)
  · intro i j
    have hi : i=j := Subsingleton.elim _ _
    simpa [U,a,drive,hi,Real.mul_self_sqrt] using hasDerivAt_const t (0:ℝ)
  · rw [W,Matrix.det_fin_one]; change Real.sqrt 2 ≠ 0; positivity

#print axioms determinant_law
#print axioms energy_law
#print axioms conservation
#print axioms rank_one_witness
end EoS.R3.Krylov

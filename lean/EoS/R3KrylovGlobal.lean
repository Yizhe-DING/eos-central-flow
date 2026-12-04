module

public import EoS.R3Krylov
public import EoS.TwoModeGlobalGlue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
noncomputable section
namespace EoS.R3.Krylov
namespace Global

open Set Metric
open scoped NNReal
variable {r : ℕ}

abbrev State (r : ℕ) := Fin r → Fin (r+1) → ℝ
def amp (p : State r) : Vec r := fun i => p i 0
def mat (p : State r) : Mat r := fun i j => p i j.succ
def pack (a : Vec r) (U : Mat r) : State r := fun i => Fin.cases (a i) (U i)
def field (p : State r) : State r := pack ((mat p).mulVec (amp p)) (drive (amp p))
def size (p : State r) := (∑ i, (amp p i)^2) + ∑ i, ∑ j, (mat p i j)^2

private theorem smooth_field : ContDiff ℝ 1 (@field r) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [field,pack,mat,amp,Matrix.mulVec,dotProduct]; fun_prop
  · simp [field,pack,drive,amp]; fun_prop

private theorem nonneg_size (p : State r) : 0 ≤ size p := by unfold size; positivity

private theorem coord_sq (p : State r) (i : Fin r) (j : Fin (r+1)) :
    (p i j)^2 ≤ size p := by
  have one (u : Fin r → ℝ) (i : Fin r) :
      u i^2 ≤ ∑ j, u j^2 := Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
  refine Fin.cases ?_ (fun j => ?_) j
  · exact (one (amp p) i).trans (le_add_of_nonneg_right (by positivity))
  · have row : (mat p i j)^2 ≤ ∑ k, (mat p i k)^2 := one _ j
    have rows : (∑ k, (mat p i k)^2) ≤ ∑ l, ∑ k, (mat p l k)^2 :=
      Finset.single_le_sum (f:=fun l => ∑ k, (mat p l k)^2) (fun l _ => by positivity) (Finset.mem_univ i)
    exact (row.trans rows).trans (le_add_of_nonneg_left (by positivity))

def cap (R : ℝ) (p : State r) := Real.smoothTransition (R+1-size p)
def cut (F : State r → State r) (R : ℝ) (p : State r) := cap R p • F p
private abbrev trunc (R : ℝ) (p : State r) := cut field R p

private theorem smooth_cut (F : State r → State r) (hf : ContDiff ℝ 1 F) (R : ℝ) : ContDiff ℝ 1 (cut F R) := by
  have h : ContDiff ℝ 1 (fun p : State r => R+1-size p) := by unfold size amp mat; fun_prop
  exact ((@Real.smoothTransition.contDiff 1).comp h).smul hf

private theorem bounded_field (F : State r → State r) (hf : ContDiff ℝ 1 F) (R : ℝ) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : State r, ‖cut F R p‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : State r) (R+2)).bddAbove_image
    (smooth_cut F hf R).continuous.norm.continuousOn
  refine ⟨max 0 B,le_max_left _ _,fun p => ?_⟩
  by_cases hp : size p ≤ R+1
  · apply le_trans _ (le_max_right 0 B)
    apply hB ⟨p,?_,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ R+2)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ R+2)).mpr
    intro j
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith only [coord_sq p i j,hp,sq_nonneg (p i j-1/2),sq_nonneg (p i j+1/2)]
  · have zero : cap R p = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [cut,zero]

private theorem trial (F : State r → State r) (hf : ContDiff ℝ 1 F) (R T : ℝ) (hR : 0 ≤ R) (hT : 0 < T) (p : State r) :
    ∃ γ : ℝ → State r, γ 0=p ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt γ (cut F R (γ t)) t := by
  obtain ⟨B,hB,bnd⟩ := bounded_field F hf R hR
  let L : ℝ≥0 := ⟨B,hB⟩
  let A : ℝ≥0 := ⟨B*T,by positivity⟩
  let t₀ : Icc (-T) T := ⟨0,by constructor <;> linarith⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall p (A:ℝ)) (smooth_cut F hf R).locallyLipschitz.locallyLipschitzOn
  have pic : IsPicardLindelof (fun _ z => cut F R z) t₀ p A 0 L K := by
    refine ⟨fun _ _ => hK,fun _ _ => continuousOn_const,fun _ _ x _ => bnd x,?_⟩
    simp [A,L,t₀]; exact le_rfl
  obtain ⟨γ,h0,hd⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ,h0,fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

private theorem diff_size {γ : ℝ → State r} {t R : ℝ} (hd : HasDerivAt γ (trunc R (γ t)) t) :
    HasDerivAt (fun s => size (γ s)) (4*cap R (γ t)*(mat (γ t)).trace) t := by
  let k := cap R (γ t)
  let a := amp (γ t)
  let U := mat (γ t)
  have da (i : Fin r) : HasDerivAt (fun s => amp (γ s) i) (k*U.mulVec a i) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) 0
  have du (i j : Fin r) : HasDerivAt (fun s => mat (γ s) i j) (k*drive a i j) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j.succ
  have D := (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (da i).pow 2)).add
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => HasDerivAt.fun_sum (u:=Finset.univ)
      (fun j _ => (du i j).pow 2)))
  convert D using 1
  · rfl
  change 4*k*U.trace = _
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,drive,Matrix.mulVec,dotProduct,mul_sub,
    mul_ite,mul_zero,Finset.sum_sub_distrib,a,U]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp_rw [Finset.mul_sum]
  have eq (i j : Fin r) : 2*amp (γ t) i*(k*(mat (γ t) i j*amp (γ t) j)) =
      2*mat (γ t) i j*(k*(amp (γ t) i*amp (γ t) j)) := by ring
  simp_rw [eq]
  simp [Matrix.trace,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros; ring

private theorem radial {γ : ℝ → State r} {t R : ℝ} (hd : HasDerivAt γ (trunc R (γ t)) t) :
    let F := fun s => Real.sqrt (1+size (γ s))
    DifferentiableAt ℝ F t ∧ |deriv F t| ≤ 2*r := by
  let p := γ t
  let rad := Real.sqrt (1+size p)
  have hp : 0<1+size p := by linarith [nonneg_size p]
  have hr : 0<rad := Real.sqrt_pos.mpr hp
  have hr2 : rad^2=1+size p := Real.sq_sqrt hp.le
  have dd := ((diff_size hd).const_add 1).sqrt hp.ne'
  refine ⟨dd.differentiableAt,?_⟩
  rw [dd.deriv]
  change |4*cap R p*(mat p).trace/(2*rad)| ≤ 2*r
  have tr : |(mat p).trace| ≤ r*rad := calc
    _ ≤ ∑ i, |mat p i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin r, rad := Finset.sum_le_sum (fun i _ =>
      (sq_le_sq₀ (abs_nonneg _) hr.le).mp (by rw [sq_abs,hr2]; exact (coord_sq p i i.succ).trans (by linarith)))
    _ = _ := by simp
  have hcap : 0 ≤ cap R p := Real.smoothTransition.nonneg _
  rw [abs_div,abs_of_pos (by positivity : 0<2*rad),abs_mul,abs_mul,
    abs_of_nonneg hcap, abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (4*1)*(r*rad) := by gcongr; exact Real.smoothTransition.le_one _
    _ = _ := by ring

/-- A smooth finite-dimensional field with a controlled radial derivative has
    solutions on arbitrarily long centered intervals. The cutoff is removed on
    that interval using the radius estimate and coercivity. -/
theorem finite_from_radius (F : State r → State r) (hf : ContDiff ℝ 1 F)
    (Q : State r → ℝ) (D C : ℝ) (hD : 0 < D) (hC : 0 ≤ C)
    (hQ : ∀ p, 0 ≤ Q p) (hsize : ∀ p, size p ≤ D*Q p)
    (hder : ∀ {γ : ℝ → State r} {t R : ℝ}, HasDerivAt γ (cut F R (γ t)) t →
      let f := fun s => Real.sqrt (1+Q (γ s))
      DifferentiableAt ℝ f t ∧ |deriv f t| ≤ C)
    (p : State r) (T : ℝ) (hT : 0<T) :
    ∃ γ : ℝ → State r, γ 0=p ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt γ (F (γ t)) t := by
  let A := Real.sqrt (1+Q p)+C*T
  let R := D*A^2
  obtain ⟨γ,h0,hd⟩ := trial F hf R T (by dsimp [R]; positivity) hT p
  let radius (t : ℝ) := Real.sqrt (1+Q (γ t))
  have rr (t : ℝ) (ht : t ∈ Ioo (-T) T) : radius t ≤ A := by
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le (s:=Ioo (-T) T) (f:=radius)
      (fun t ht => (hder (hd t ht)).1)
      (fun t ht => by rw [Real.norm_eq_abs]; exact (hder (hd t ht)).2)
      (convex_Ioo _ _) (show (0:ℝ) ∈ Ioo (-T) T from ⟨by linarith, hT⟩) ht
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at hh
    have ini : radius 0 = Real.sqrt (1+Q p) := by simp [radius,h0]
    have absT : |t| ≤ T := abs_le.mpr ⟨ht.1.le,ht.2.le⟩
    dsimp [A]
    linarith only [(abs_le.mp hh).2,ini,mul_le_mul_of_nonneg_left absT hC]
  refine ⟨γ,h0,fun t ht => ?_⟩
  have h1 := mul_self_le_mul_self (Real.sqrt_nonneg (1+Q (γ t))) (rr t ht)
  have sq : (radius t)^2 = 1+Q (γ t) := Real.sq_sqrt (by linarith [hQ (γ t)])
  have hsz : size (γ t) ≤ R := (hsize _).trans (mul_le_mul_of_nonneg_left
    (by nlinarith only [h1,sq] : Q (γ t) ≤ A^2) hD.le)
  have c1 : cap R (γ t) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simpa [cut,c1] using hd t ht

private theorem finite (p : State r) (T : ℝ) (hT : 0<T) :
    ∃ γ : ℝ → State r, γ 0=p ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt γ (field (γ t)) t :=
  finite_from_radius field smooth_field size 1 (2*r) zero_lt_one (by positivity)
    nonneg_size (by simp) radial p T hT

end Global
open Global

theorem global_existence : ExistenceStatement := by
  intro r b M sym
  obtain ⟨γ,h0,hd⟩ := TwoMode.glue_intervals field smooth_field (pack b M) (finite (pack b M))
  let a (t : ℝ) := amp (γ t)
  let U (t : ℝ) := mat (γ t)
  have da (t : ℝ) (i : Fin r) : HasDerivAt (fun s => a s i) ((U t).mulVec (a t) i) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp (hd t) i) 0
  have du (t : ℝ) (i j : Fin r) : HasDerivAt (fun s => U s i j) (drive (a t) i j) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp (hd t) i) j.succ
  have a0 : a 0=b := by dsimp [a,amp]; rw [h0]; rfl
  have U0 : U 0=M := by dsimp [U,mat]; rw [h0]; rfl
  refine ⟨a,U,fun t => ⟨?_,da t,du t⟩,a0,U0⟩
  ext i j
  have dz (s : ℝ) : HasDerivAt (fun s => U s j i-U s i j) 0 s := by
    convert (du s j i).sub (du s i j) using 1
    simp [drive,eq_comm,mul_comm]
  have eq := is_const_of_deriv_eq_zero (fun s => (dz s).differentiableAt) (fun s => (dz s).deriv) t 0
  change U t j i=U t i j
  rw [U0] at eq
  have sy := congrFun (congrFun sym.eq i) j
  change M j i=M i j at sy
  linarith

#print axioms global_existence
end EoS.R3.Krylov

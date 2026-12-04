module

public import EoS.R3TraceStatement
public import EoS.R3Krylov

@[expose] public section
noncomputable section
namespace EoS.R3.TraceCoupling
open Krylov
variable {r : ℕ} {μ : ℝ} {a : ℝ → Vec r} {U : ℝ → Mat r}

theorem scalar_entry (a : Vec r) (μ : ℝ) (i j : Fin r) :
    driveμ μ a i j = scalarDrive (2-μ*mass a) a i j := by
  by_cases h : i=j <;> simp [driveμ,drive,scalarDrive,h]; ring

theorem rates_at (t : ℝ)
    (da : ∀ i, HasDerivAt (fun s => a s i) ((U t).mulVec (a t) i) t)
    (dU : ∀ i j, HasDerivAt (fun s => U s i j) (driveμ μ (a t) i j) t) :
    HasDerivAt (fun s => W (a s) (U s)) ((U t).trace*W (a t) (U t)) t ∧
    HasDerivAt (fun s => energy (a s) (U s)) ((2-μ*mass (a t))*(U t).trace) t ∧
    HasDerivAt (fun s => (U s).trace) (2*r-beta r μ*mass (a t)) t := by
  have du := dU
  simp_rw [scalar_entry] at du
  refine ⟨scalar_determinant _ t da du, scalar_energy _ t da du,?_⟩
  have dt := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => du i i)
  convert dt using 1
  · rfl
  simp only [scalarDrive,beta,mass,ite_true,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← sq]
  ring

theorem rates (sol : Solvesμ μ a U) (t : ℝ) :
    HasDerivAt (fun s => W (a s) (U s)) ((U t).trace*W (a t) (U t)) t ∧
    HasDerivAt (fun s => energy (a s) (U s)) ((2-μ*mass (a t))*(U t).trace) t ∧
    HasDerivAt (fun s => (U s).trace) (2*r-beta r μ*mass (a t)) t :=
  rates_at t (sol t).2.1 (sol t).2.2

theorem mechanism : MechanismStatement := by
  intro r μ a U sol t
  obtain ⟨dw,de,_⟩ := rates sol t
  refine ⟨dw,fun nz => ?_⟩
  have d := de.sub ((dw.log nz).const_mul 2)
  simp only [integral,Real.log_abs]
  convert d using 1
  simp [mul_div_cancel_right₀ _ nz]; ring

theorem metric_rate_at (hb : 0 < beta r μ) (t : ℝ)
    (da : ∀ i, HasDerivAt (fun s => a s i) ((U t).mulVec (a t) i) t)
    (dU : ∀ i j, HasDerivAt (fun s => U s i j) (driveμ μ (a t) i j) t) :
    HasDerivAt (fun s => metricEnergy μ (a s) (U s)) (2/beta r μ*(U t).trace) t := by
  obtain ⟨_,de,du⟩ := rates_at t da dU
  convert de.sub ((du.pow 2).const_mul (μ/(2*beta r μ))) using 1
  · rfl
  · simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp [hb.ne']; dsimp [beta]; ring

theorem metric_rate (sol : Solvesμ μ a U) (hb : 0 < beta r μ) (t : ℝ) :
    HasDerivAt (fun s => metricEnergy μ (a s) (U s)) (2/beta r μ*(U t).trace) t :=
  metric_rate_at hb t (sol t).2.1 (sol t).2.2

theorem signed_conserved (sol : Solvesμ μ a U) (hb : 0 < beta r μ) (t : ℝ) :
    W (a t) (U t)*Real.exp (-beta r μ*metricEnergy μ (a t) (U t)/2) =
      W (a 0) (U 0)*Real.exp (-beta r μ*metricEnergy μ (a 0) (U 0)/2) := by
  let f (s : ℝ) := W (a s) (U s)*Real.exp (-beta r μ*metricEnergy μ (a s) (U s)/2)
  have dz (s : ℝ) : HasDerivAt f 0 s := by
    have d := (rates sol s).1.mul ((((metric_rate sol hb s).const_mul (-beta r μ)).div_const 2).exp)
    convert d using 1
    field_simp [hb.ne']; ring
  exact is_const_of_deriv_eq_zero (fun s => (dz s).differentiableAt) (fun s => (dz s).deriv) t 0

theorem first_integral : FirstIntegralStatement := by
  intro r μ hb a U sol h0 t
  have eq := signed_conserved sol hb t
  have nz : W (a t) (U t) ≠ 0 := by
    intro h; rw [h,zero_mul] at eq
    exact (mul_ne_zero h0 (Real.exp_pos _).ne') eq.symm
  have hlog := congrArg Real.log eq
  rw [Real.log_mul nz (Real.exp_pos _).ne',Real.log_mul h0 (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp] at hlog
  refine ⟨nz,?_⟩
  simp only [corrected,Real.log_abs]
  field_simp [hb.ne']; linarith

theorem witness : WitnessStatement := by
  let a : ℝ → Vec 1 := fun _ _ => Real.sqrt (20/13)
  let U : ℝ → Mat 1 := fun _ => 0
  refine ⟨a,U,fun t => ⟨Matrix.isSymm_zero,?_,?_⟩,by norm_num [beta],?_⟩
  · intro i
    simpa [U,a] using hasDerivAt_const t (Real.sqrt (20/13))
  · intro i j
    have hi : i=j := Subsingleton.elim _ _
    have hz : driveμ (3/10) (a t) i j=0 := by
      simp only [driveμ,drive,mass,a,hi,ite_true,Fin.sum_univ_one]
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 20/13)]
    rw [hz]; exact hasDerivAt_const t (0:ℝ)
  · rw [W,Matrix.det_fin_one]; change Real.sqrt (20/13) ≠ 0; positivity

#print axioms mechanism
#print axioms first_integral
#print axioms witness
end EoS.R3.TraceCoupling

module

public import EoS.R3Trace
public import EoS.R3KrylovBounds

@[expose] public section
noncomputable section
namespace EoS.R3.TraceCoupling
open Krylov
variable {r : ℕ} {μ : ℝ}

theorem controls_energy (a : Vec r) (U : Mat r) (hb : 0 < beta r μ) :
    energy a U ≤ max 1 (beta r μ)*metricEnergy μ a U := by
  have E := (coord_energy a U).1
  have traceSq : U.trace^2 ≤ (r:ℝ)*(2*energy a U) := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin r => (1:ℝ)) (fun i => U i i)
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at cs
    refine le_trans cs (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have diag : (∑ i, (U i i)^2) ≤ ∑ i, ∑ j, (U i j)^2 := Finset.sum_le_sum (fun i _ =>
      Finset.single_le_sum (f:=fun j => (U i j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    dsimp [energy]
    linarith only [diag, Finset.sum_nonneg (s:=Finset.univ) (f:=fun i => (a i)^2) (fun i _ => sq_nonneg _)]
  by_cases hm : 0 ≤ μ
  · have hb' : 1 ≤ beta r μ := by unfold beta; linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hm]
    rw [max_eq_right hb',metricEnergy,mul_sub]
    have div : beta r μ*(μ/(2*beta r μ)*U.trace^2) = μ*U.trace^2/2 := by field_simp
    rw [div]; dsimp [beta]
    nlinarith only [mul_le_mul_of_nonneg_left traceSq hm]
  · have hb' : beta r μ ≤ 1 := by unfold beta; linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) r) (le_of_not_ge hm)]
    rw [max_eq_left hb',one_mul,metricEnergy]
    linarith only [mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (le_of_not_ge hm) (by positivity : 0 ≤ 2*beta r μ)) (sq_nonneg U.trace)]

private theorem avg_primitive {a : ℝ → Vec r} {U : ℝ → Mat r}
    (sol : Solvesμ μ a U) (hb : 0 < beta r μ) (i j : Fin r) (t : ℝ) :
    HasDerivAt (fun s => U s i j - (if i=j then μ/beta r μ*(U s).trace else 0))
      ((if i=j then 2/beta r μ else 0) - a t i*a t j) t := by
  by_cases hij : i=j
  · simp only [hij,ite_true]
    convert ((sol t).2.2 j j).sub (((rates sol t).2.2).const_mul (μ/beta r μ)) using 1
    dsimp [driveμ,drive]; simp only [ite_true]; field_simp [hb.ne']; dsimp [beta]; ring
  · simpa [driveμ,drive,hij] using (sol t).2.2 i j

theorem bounded_average : TraceCoupling.BoundedAverageStatement := by
  intro r μ hb a U sol h0
  let L := max 1 (beta r μ)
  let Q (t : ℝ) := metricEnergy μ (a t) (U t)
  let γ := beta r μ/2
  let J := |W (a 0) (U 0)| *Real.exp (-(γ*Q 0))
  have hl : 0<L := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have lower (t : ℝ) : energy (a t) (U t) ≤ L*Q t := controls_energy _ _ hb
  have posQ (t : ℝ) : 0 ≤ Q t := nonneg_of_mul_nonneg_right ((coord_energy _ _).1.trans (lower t)) hl
  have coord (t : ℝ) : (∀ i, (a t i)^2 ≤ (2*L)*Q t) ∧ (∀ i j, (U t i j)^2 ≤ (2*L)*Q t) := by
    obtain ⟨_,ha,hm⟩ := coord_energy (a t) (U t)
    exact ⟨fun i => by linarith only [ha i,lower t], fun i j => by linarith only [hm i j,lower t]⟩
  have law (t : ℝ) : |W (a t) (U t)| *Real.exp (-(γ*Q t))=J := by
    have eq := congrArg abs (signed_conserved sol hb t)
    simp only [abs_mul,abs_of_pos (Real.exp_pos _)] at eq
    simpa [J,γ,Q,div_mul_eq_mul_div,neg_mul,neg_div] using eq
  obtain ⟨K,hK,bnd⟩ := bounds_of_weight a U Q (by positivity : 0<2*L) (by dsimp [γ]; positivity)
    (show 0<J by dsimp [J]; positivity) posQ coord law
  let B := K+|μ/beta r μ| *(r:ℝ)*K
  have Bpos : 0 < B := by dsimp [B]; positivity
  have hKB : K ≤ 2*B := by
    dsimp [B]; linarith [mul_nonneg (mul_nonneg (abs_nonneg (μ/beta r μ)) (Nat.cast_nonneg r)) hK.le]
  refine ⟨2*B,by positivity,fun t => ⟨(one_div_le_one_div_of_le hK hKB).trans (bnd t).1,
    fun i => ((bnd t).2.1 i).trans hKB,fun i j => ((bnd t).2.2 i j).trans hKB⟩,?_⟩
  intro T hT i j
  let F (t : ℝ) := U t i j - (if i=j then μ/beta r μ*(U t).trace else 0)
  let c : ℝ := if i=j then 2/beta r μ else 0
  have Fb (t : ℝ) : |F t| ≤ B := by
    have tr : |(U t).trace| ≤ r*K := calc
      _ ≤ ∑ i, |U t i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin r, K := Finset.sum_le_sum (fun i _ => (bnd t).2.2 i i)
      _ = _ := by simp
    dsimp only [F]
    apply (abs_sub _ _).trans
    have prod := mul_le_mul_of_nonneg_left tr (abs_nonneg (μ/beta r μ))
    dsimp only [B]
    split_ifs
    · rw [abs_mul]; linarith only [(bnd t).2.2 i j,prod]
    · rw [abs_zero,add_zero]
      linarith only [(bnd t).2.2 i j,mul_nonneg (mul_nonneg (abs_nonneg (μ/beta r μ)) (Nat.cast_nonneg r)) hK.le]
  have cont (i : Fin r) : Continuous (fun t => a t i) :=
    continuous_iff_continuousAt.mpr fun t => ((sol t).2.1 i).continuousAt
  have hg : Continuous (fun t => a t i*a t j) := (cont i).mul (cont j)
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T)
    (fun t _ => avg_primitive sol hb i j t) ((continuous_const.sub hg).intervalIntegrable _ _)
  change (∫ t in (0:ℝ)..T, c-a t i*a t j) = F T - F 0 at eqn
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const] at eqn
  simp only [sub_zero,smul_eq_mul] at eqn
  change |(∫ t in (0:ℝ)..T, a t i*a t j)/T-c| ≤ 2*B/T
  rw [show (∫ t in (0:ℝ)..T, a t i*a t j)/T-c=(F 0-F T)/T by field_simp; linarith,abs_div,abs_of_pos hT]
  apply div_le_div_of_nonneg_right _ hT.le
  linarith only [abs_sub (F 0) (F T),Fb 0,Fb T]

#print axioms bounded_average
end EoS.R3.TraceCoupling

module

public import EoS.R3KrylovStatement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace EoS.R3.Krylov
open Filter

theorem coord_energy {r : ℕ} (a : Vec r) (U : Mat r) :
    0 ≤ energy a U ∧ (∀ i, (a i)^2 ≤ 2*energy a U) ∧ (∀ i j, (U i j)^2 ≤ 2*energy a U) := by
  have ha : 0 ≤ ∑ i, (a i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have row i : 0 ≤ ∑ j, (U i j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU : 0 ≤ ∑ i, ∑ j, (U i j)^2 := Finset.sum_nonneg fun i _ => row i
  unfold energy
  refine ⟨by linarith, fun i => ?_, fun i j => ?_⟩
  · linarith only [Finset.single_le_sum (f:=fun i => (a i)^2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ i), hU]
  · have h1 := Finset.single_le_sum (f:=fun j => (U i j)^2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f:=fun i => ∑ j, (U i j)^2) (fun k _ => row k) (Finset.mem_univ i)
    linarith

theorem det_bound {r : ℕ} (a : Vec r) (U : Mat r) {B : ℝ} (hb : 1 ≤ B)
    (ha : ∀ i, |a i| ≤ B) (hU : ∀ i j, |U i j| ≤ B) :
    |W a U| ≤ (Fintype.card (Equiv.Perm (Fin r)) : ℝ)*(((r:ℝ)+1)*B)^((r+1)*r) := by
  let L := ((r:ℝ)+1)*B
  have hL : 1 ≤ L := by dsimp [L]; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (show 0 ≤ B by linarith)]
  have coords (j : ℕ) (i : Fin r) : |vector a U j i| ≤ L^(j+1) := by
    induction j generalizing i with
    | zero =>
      simp only [Nat.zero_add,pow_one,vector]
      exact (ha i).trans (by dsimp [L]; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (show 0 ≤ B by linarith)])
    | succ j ih =>
      change |∑ k, U i k*vector a U j k| ≤ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _k : Fin r, B*L^(j+1) := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul]
          exact mul_le_mul (hU i k) (ih k) (abs_nonneg _) (by linarith)
        _ = (r:ℝ)*(B*L^(j+1)) := by simp
        _ ≤ L^(j+1+1) := by
          rw [pow_succ L (j+1)]
          have hB : (r:ℝ)*B ≤ L := by dsimp [L]; linarith
          linarith only [mul_le_mul_of_nonneg_right hB (pow_nonneg (show 0 ≤ L by linarith) (j+1))]
  unfold W
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (σ : Equiv.Perm (Fin r)) :
      |((σ.sign : ℤ) : ℝ) * ∏ i, frame a U (σ i) i| ≤ L^((r+1)*r) := by
    rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one,one_mul,Finset.abs_prod]
    calc
      _ ≤ ∏ _i : Fin r, L^(r+1) := by
        apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro i _
        exact (coords i.val (σ i)).trans (pow_le_pow_right₀ hL (by omega))
      _ = _ := by simp [pow_mul]
  simpa [L] using (Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => hterm σ))

/-- A conserved exponential of a coercive quadratic weight dominates the
polynomial Krylov frame. The weight may depend on the trace coupling. -/
theorem bounds_of_weight {r : ℕ} (a : ℝ → Vec r) (U : ℝ → Mat r) (Q : ℝ → ℝ)
    {D γ J : ℝ} (hD : 0 < D) (hγ : 0 < γ) (hj : 0 < J) (hQ : ∀ t, 0 ≤ Q t)
    (hcoords : ∀ t, (∀ i, (a t i)^2 ≤ D*Q t) ∧ (∀ i j, (U t i j)^2 ≤ D*Q t))
    (hJ : ∀ t, |W (a t) (U t)| * Real.exp (-(γ*Q t)) = J) :
    ∃ K : ℝ, 0 < K ∧ ∀ t, 1/K ≤ |W (a t) (U t)| ∧
      (∀ i, |a t i| ≤ K) ∧ (∀ i j, |U t i j| ≤ K) := by
  let n := (r+1)*r
  let C := (Fintype.card (Equiv.Perm (Fin r)) : ℝ)*((2+D)*((r:ℝ)+1)/γ)^n
  have tend : Tendsto (fun u : ℝ => C*(u^n*Real.exp (-u))) atTop (nhds 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul C
  have eventuallySmall := tend.eventually (gt_mem_nhds hj)
  obtain ⟨R,hR⟩ := eventually_atTop.1 eventuallySmall
  have bound (t : ℝ) : Q t ≤ max 1 (R/γ) := by
    by_contra! h
    have hq : 1 < Q t := (le_max_left _ _).trans_lt h
    have htR : R ≤ γ*Q t := by
      have := (div_le_iff₀ hγ).mp ((le_max_right 1 (R/γ)).trans h.le)
      linarith
    obtain ⟨ha,hm⟩ := hcoords t
    have hc {v : ℝ} (hv : v^2 ≤ D*(Q t)) : |v| ≤ (2+D)*(Q t) := by
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (v+1),mul_nonneg hD.le (show 0 ≤ Q t by linarith)],by nlinarith [sq_nonneg (v-1),mul_nonneg hD.le (show 0 ≤ Q t by linarith)]⟩
    have hdet := det_bound (a t) (U t) (B:=(2+D)*(Q t)) (by nlinarith only [hq,mul_nonneg hD.le (show 0 ≤ Q t by linarith)])
      (fun i => hc (ha i)) (fun i j => hc (hm i j))
    have ident : (((r:ℝ)+1)*((2+D)*(Q t)))^n = ((2+D)*((r:ℝ)+1)/γ)^n*(γ*Q t)^n := by
      rw [←mul_pow]; congr 1; field_simp
    change _ ≤ _ * (((r:ℝ)+1)*((2+D)*(Q t)))^n at hdet
    rw [ident] at hdet
    have hsmall := hR (γ*Q t) htR
    change C*((γ*Q t)^n*Real.exp (-(γ*Q t))) < J at hsmall
    have he := mul_le_mul_of_nonneg_right hdet (Real.exp_pos (-(γ*Q t))).le
    rw [hJ] at he
    dsimp only [C] at hsmall
    linarith only [he,hsmall]
  let K := 2+D*(max 1 (R/γ)) + J⁻¹
  have hpos : 0 < K := by dsimp [K]; linarith [mul_nonneg hD.le (show 0 ≤ max 1 (R/γ) by linarith [le_max_left 1 (R/γ)]), inv_pos.mpr hj]
  have coords {t v : ℝ} (hv : v^2 ≤ D*Q t) : |v| ≤ K := by
    dsimp [K]; apply abs_le.mpr
    constructor <;> nlinarith only [hv,mul_le_mul_of_nonneg_left (bound t) hD.le,sq_nonneg (v-1),sq_nonneg (v+1),
      mul_nonneg hD.le (show 0 ≤ max 1 (R/γ) by linarith [le_max_left 1 (R/γ)]), (inv_pos.mpr hj).le]
  have hcoordU t i j := coords ((hcoords t).2 i j)
  refine ⟨K,hpos,fun t => ⟨?_,fun i => coords ((hcoords t).1 i), hcoordU t⟩⟩
  · have hq := hQ t
    have hle : Real.exp (-(γ*Q t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hγ.le hq])
    have hW : J ≤ |W (a t) (U t)| := by
      linarith only [hJ t,mul_le_mul_of_nonneg_left hle (abs_nonneg (W (a t) (U t)))]
    apply le_trans _ hW
    apply (div_le_iff₀ hpos).mpr
    have hi : J*J⁻¹=1 := mul_inv_cancel₀ hj.ne'
    dsimp [K]; nlinarith only [hi,mul_nonneg (mul_nonneg hj.le hD.le) (show 0 ≤ max 1 (R/γ) by linarith [le_max_left 1 (R/γ)]),hj.le]

theorem bounded_of_conservation (conserve : ConservationStatement) : BoundedAverageStatement := by
  intro r a U ode hn
  let Q t := energy (a t) (U t)
  let J := Real.exp (-(integral (a 0) (U 0))/2)
  have hj : 0 < J := Real.exp_pos _
  have hJ (t : ℝ) : |W (a t) (U t)| *Real.exp (-(Q t)/2) = J := by
    obtain ⟨hW,hI⟩ := conserve r a U ode hn t
    dsimp [J]
    rw [← hI,integral,show -(energy (a t) (U t)-2*Real.log |W (a t) (U t)|)/2 =
      Real.log |W (a t) (U t)| + (-(Q t)/2) by dsimp [Q]; ring,Real.exp_add,Real.exp_log (abs_pos.mpr hW)]
  obtain ⟨K,hK,allBounds⟩ := bounds_of_weight a U Q (D:=2) (γ:=1/2) (J:=J)
    (by norm_num) (by norm_num) hj (fun t => (coord_energy _ _).1)
    (fun t => (coord_energy _ _).2) (fun t => by rw [show -(1/2*Q t) = -(Q t)/2 by ring]; exact hJ t)
  refine ⟨K,hK,allBounds,?_⟩
  have hcoordU t := (allBounds t).2.2
  intro T ht i j
  let c : ℝ := if i=j then 2 else 0
  have ca (i : Fin r) : Continuous (fun t => a t i) :=
    continuous_iff_continuousAt.mpr fun t => ((ode t).2.1 i).continuousAt
  have hg : Continuous (fun t => a t i * a t j) := (ca i).mul (ca j)
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T)
    (fun t _ => (ode t).2.2 i j) ((continuous_const.sub hg).intervalIntegrable _ _)
  change (∫ t in (0:ℝ)..T, c-a t i*a t j) = U T i j-U 0 i j at eqn
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),intervalIntegral.integral_const] at eqn
  simp only [sub_zero,smul_eq_mul] at eqn
  change |(∫ t in (0:ℝ)..T, a t i*a t j)/T-c| ≤ 2*K/T
  rw [show (∫ t in (0:ℝ)..T, a t i*a t j)/T-c=(U 0 i j-U T i j)/T by field_simp; linarith,
    abs_div,abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  linarith only [abs_sub (U 0 i j) (U T i j),hcoordU 0 i j,hcoordU T i j]

end EoS.R3.Krylov

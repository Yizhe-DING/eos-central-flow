module

public import EoS.ClassALocal
public import EoS.StatementsR2

@[expose] public section
noncomputable section
namespace EoS.ClassA

/-- While the depleted seed is below its natural amplitude, the sharpness rises
by at least ε/2 each step. An exponential envelope controls the amplitude up
to a fixed fraction of the predicted excursion time. -/
theorem depleted_excursion (D : ℕ → Coeff) (T E ε x : ℝ) (z : ℕ → ℝ × ℝ)
    (z0 : z 0 = (x,0)) (next : ∀ i, z (i+1) = step (D i) ε (z i))
    (hT : 0 < T) (hE : 1 ≤ E) (he : 0 < ε)
    (hx : |x| = Real.sqrt ε * Real.exp (-E))
    (hsmall : ε * budget T (1 + 2*E) ≤ 1/65536)
    (hview : Real.sqrt (ε*(1+E)) ≤ T) :
    ∃ k : ℕ, k*ε ≤ T ∧ Real.sqrt (ε*(1+E))/64 ≤ (z k).2 := by
  let R := Real.sqrt (ε*(1+E))
  have hRp : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR2 : R^2 = ε*(1+E) := Real.sq_sqrt (by positivity)
  have hbudget : 1 ≤ budget T (1+2*E) := by
    have hexp : 1 ≤ Real.exp (512*(3*T+4)) := Real.one_le_exp (by positivity)
    dsimp [budget]
    nlinarith [mul_nonneg (show 0 ≤ 8*(16+3*(1+2*E))-1 by linarith)
      (sub_nonneg.mpr hexp)]
  have he1 : ε ≤ 1/65536 := by nlinarith [mul_le_mul_of_nonneg_left hbudget he.le]
  have hδ : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  have hδ2 : (Real.sqrt ε)^2 = ε := Real.sq_sqrt he.le
  have hδsmall : Real.sqrt ε ≤ 1 := by nlinarith
  have hδR : Real.sqrt ε ≤ R := by nlinarith [mul_nonneg he.le (by linarith : 0 ≤ E)]
  have hgrid : 32*ε ≤ R := by
    nlinarith [mul_nonneg he.le (show 0 ≤ 1-1024*ε by linarith),
      mul_nonneg he.le (show 0 ≤ E by linarith),
      mul_nonneg hRp.le (show 0 ≤ 32*ε by positivity)]
  let K := ⌈R/(32*ε)⌉₊
  have hden : 0 < 32*ε := by positivity
  have hKlo := (div_le_iff₀ hden).1 (Nat.le_ceil (R/(32*ε)))
  have hKhi := mul_lt_mul_of_pos_right
    (Nat.ceil_lt_add_one (a := R/(32*ε)) (by positivity)) hden
  rw [add_mul, div_mul_cancel₀ _ hden.ne'] at hKhi
  have hKtime : (K:ℝ)*ε ≤ R/8 := by dsimp [K]; nlinarith
  have htime {i : ℕ} (hi : i ≤ K) : (i:ℝ)*ε ≤ R/8 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) he.le).trans hKtime
  have hgain {i : ℕ} (hi : i ≤ K) : 3*(i:ℝ)*R ≤ E := by
    have h := mul_le_mul_of_nonneg_right (htime hi) hRp.le
    have h' : (3*(i:ℝ)*R - E)*ε ≤ 0 := by
      nlinarith [mul_nonneg he.le (sub_nonneg.mpr hE)]
    exact le_of_not_gt fun hn => (not_lt_of_ge h') (mul_pos (sub_pos.mpr hn) he)
  have envelope : ∀ i : ℕ, i ≤ K →
      (i:ℝ)*ε/2 ≤ (z i).2 ∧ (z i).2 ≤ (i:ℝ)*ε ∧
        |(z i).1| ≤ Real.sqrt ε * Real.exp (3*(i:ℝ)*R-E) := by
    intro i
    induction i with
    | zero => intro _; simpa [z0] using hx.le
    | succ i ih =>
      intro hi
      have hi' := Nat.le_of_succ_le hi
      obtain ⟨hylo,hyhi,hxenv⟩ := ih hi'
      have hxb : |(z i).1| ≤ Real.sqrt ε := hxenv.trans <| by
        simpa using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hgain hi'))) hδ
      have hx2 : (z i).1^2 ≤ ε := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hxb 2
        simpa only [sq_abs, hδ2] using hsq
      have hyr : |(z i).2| ≤ R/8 :=
        abs_le.mpr ⟨by linarith [show 0 ≤ (i:ℝ)*ε/2 by positivity],hyhi.trans (htime hi')⟩
      have hrem := (D i).remainder (z i).1 (hxb.trans hδsmall)
      have hax : |(D i).a * (z i).1| ≤ Real.sqrt ε := by
        simpa only [abs_mul, one_mul] using
          mul_le_mul (D i).cubic hxb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      have hquart : |(z i).1^2*(4*(D i).psi (z i).1 + (z i).1*deriv (D i).psi (z i).1)| ≤ ε := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_left hrem (sq_nonneg _)).trans (by simpa using hx2)
      have hfac : |-(1 + ((z i).2 + (D i).a*(z i).1 +
            (z i).1^2*(4*(D i).psi (z i).1 + (z i).1*deriv (D i).psi (z i).1)))| ≤
          Real.exp (3*R) := by
        rw [abs_neg]
        calc
          _ ≤ 1 + (|(z i).2| + |(D i).a*(z i).1| +
                |(z i).1^2*(4*(D i).psi (z i).1 + (z i).1*deriv (D i).psi (z i).1)|) := by
            let a := (z i).2
            let b := (D i).a*(z i).1
            let c := (z i).1^2 * (4*(D i).psi (z i).1 + (z i).1*deriv (D i).psi (z i).1)
            change |1+(a+b+c)| ≤ 1 + (|a|+|b|+|c|)
            have one := abs_add_le (1:ℝ) (a+b+c)
            rw [abs_one] at one
            linarith only [one, abs_add_le a b, abs_add_le (a+b) c]
          _ ≤ 3*R + 1 := by linarith
          _ ≤ _ := Real.add_one_le_exp _
      have hz : z (i+1) = _ := (next i).trans (step_eq (D i) ε (z i).1 (z i).2)
      rw [hz]
      dsimp only [Prod.fst, Prod.snd]
      push_cast
      refine ⟨by linarith, by nlinarith [sq_nonneg (z i).1], ?_⟩
      rw [abs_mul]
      calc
        _ ≤ Real.exp (3*R) * (Real.sqrt ε * Real.exp (3*(i:ℝ)*R-E)) :=
          mul_le_mul hfac hxenv (abs_nonneg _) (Real.exp_pos _).le
        _ = _ := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
  refine ⟨K, hKtime.trans (by change R ≤ T at hview; linarith), ?_⟩
  have hbottom := (envelope K le_rfl).1
  change R/64 ≤ (z K).2
  change R ≤ (K:ℝ)*(32*ε) at hKlo
  linarith

theorem seed_excursion_lower (D : Coeff)
    (T E ε x : ℝ) (hT : 0 < T) (hE : 1 ≤ E) (he : 0 < ε)
    (hx : |x| = Real.sqrt ε * Real.exp (-E))
    (hsmall : ε * budget T (1 + 2*E) ≤ 1/65536)
    (hview : Real.sqrt (ε*(1+E)) ≤ T) :
    ∃ k : ℕ, k*ε ≤ T ∧ Real.sqrt (ε*(1+E))/64 ≤ (orbit D ε x 0 k).2 := depleted_excursion (fun _ => D) T E ε x (orbit D ε x 0) rfl
    (fun _ => rfl) hT hE he hx hsmall hview

end EoS.ClassA

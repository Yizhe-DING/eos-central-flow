module

public import EoS.StatementsR2

@[expose] public section
noncomputable section
namespace EoS.ClassA

/-- A moving energy envelope. The normal increment pays for every occurrence
of the squared amplitude in the exponent, including the last step. -/
theorem envelope {T M ε x y a : ℝ} (z : ℕ → ℝ × ℝ)
    (ht : 0 ≤ T) (hm : 0 ≤ M) (he : 0 < ε) (hx : x ≠ 0) (ha : |a| ≤ 1)
    (hinit : y^2/ε + q ε x + |Real.log (q ε x)| ≤ M)
    (hsmall : ε * budget T M ≤ 1/65536) (z0 : z 0 = (x,y))
    (normal : ∀ k, (z (k+1)).2 = (z k).2 + ε*(1-q ε (z k).1/2))
    (coer : ∀ X Y : ℝ, X ≠ 0 → |X| ≤ 1/4 →
      1+Y^2/ε+q ε X ≤ 8*en a ε X Y)
    (inc : ∀ k, (z k).1 ≠ 0 → |(z k).1| ≤ 1/16 → |(z k).2| ≤ 1/16 →
      (z (k+1)).1 ≠ 0 ∧ |(z (k+1)).1| ≤ 1/4 ∧
      en a ε (z (k+1)).1 (z (k+1)).2 ≤
        en a ε (z k).1 (z k).2 * (1+512*ε*(1+q ε (z k).1))) :
    ∀ k : ℕ, k*ε ≤ T →
      (z k).1 ≠ 0 ∧ |(z k).1| ≤ Real.sqrt (ε*budget T M) ∧
      |(z k).2| ≤ Real.sqrt (ε*budget T M) := by
  let B := budget T M
  let A := 16+3*M
  have hA : 0 < A := by dsimp [A]; linarith
  have hExp : 1 ≤ Real.exp (512*(3*T+4)) := Real.one_le_exp (by linarith)
  have hMB : M ≤ B := by
    dsimp [B,budget]; nlinarith [mul_nonneg (show 0 ≤ 16+3*M by linarith) (sub_nonneg.mpr hExp)]
  have hδ : Real.sqrt (ε*B) ≤ 1/16 := by
    apply Real.sqrt_le_iff.mpr
    change ε*B ≤ _ at hsmall
    constructor <;> norm_num; linarith
  have cpos (X : ℝ) : 0 ≤ q ε X := div_nonneg (sq_nonneg _) he.le
  have fromsq {X : ℝ} (hs : X^2/ε ≤ B) : |X| ≤ Real.sqrt (ε*B) := by
    have hh := (div_le_iff₀ he).mp hs
    rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; linarith
  have hx0 := fromsq (X:=x) (by
    change q ε x ≤ B
    linarith [div_nonneg (sq_nonneg y) he.le, abs_nonneg (Real.log (q ε x))])
  have hy0 := fromsq (X:=y) (by linarith [cpos x, abs_nonneg (Real.log (q ε x))])
  have hx1 : |x| ≤ 1 := by linarith [hx0.trans hδ]
  have e0 : en a ε x y ≤ A := by
    have hax : |a*x| ≤ 1 := by rw [abs_mul]; simpa using mul_le_mul ha hx1 (abs_nonneg x) (by norm_num : (0:ℝ) ≤ 1)
    have hprod := abs_le.mp hax
    unfold en; dsimp [A]
    nlinarith only [hinit, hprod.1, mul_nonneg (cpos x) (sub_nonneg.mpr hprod.2),
      neg_le_abs (Real.log (q ε x)), abs_nonneg (Real.log (q ε x)),
      div_nonneg (sq_nonneg y) he.le, cpos x]
  let S (k : ℕ) := 512*(3*(k:ℝ)*ε + 2*(y-(z k).2))
  have claim (k : ℕ) (hk : k*ε ≤ T) :
      ((z k).1 ≠ 0 ∧ |(z k).1| ≤ Real.sqrt (ε*B) ∧ |(z k).2| ≤ Real.sqrt (ε*B)) ∧
      en a ε (z k).1 (z k).2 ≤ A * Real.exp (S k) := by
    induction k with
    | zero =>
      have hS : S 0 = 0 := by simp [S,z0]
      simpa [z0,hS] using And.intro (And.intro hx (And.intro hx0 hy0)) e0
    | succ k ih =>
      have hh := ih (by push_cast at hk; linarith only [hk, he])
      obtain ⟨⟨hn,hX,hY⟩,hE⟩ := hh
      obtain ⟨hn',hX',hstep⟩ := inc k hn (hX.trans hδ) (hY.trans hδ)
      let w := 512*ε*(1+q ε (z k).1)
      have hw : 0 ≤ 1+w := by dsimp [w]; linarith only [mul_nonneg he.le (cpos (z k).1),he]
      have hs : S (k+1) = S k + w := by simp only [S,w,normal,Nat.cast_add,Nat.cast_one]; ring
      have hp : en a ε (z (k+1)).1 (z (k+1)).2 ≤ A * Real.exp (S (k+1)) := by
        calc
          _ ≤ en a ε (z k).1 (z k).2 * (1+w) := hstep
          _ ≤ (A * Real.exp (S k)) * (1+w) := mul_le_mul_of_nonneg_right hE hw
          _ ≤ (A * Real.exp (S k)) * Real.exp w := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith [Real.add_one_le_exp w]
          _ = _ := by rw [hs, Real.exp_add]; ring
      have hYn : -(1:ℝ) ≤ (z (k+1)).2 := by
        rw [normal, q]; have hsq : (z k).1^2 ≤ 1 := by
          nlinarith only [sq_abs (z k).1, mul_self_le_mul_self (abs_nonneg (z k).1) (hX.trans hδ)]
        have hid : ε*(1-(z k).1^2/ε/2) = ε-(z k).1^2/2 := by field_simp
        rw [hid]; linarith only [hsq,he,(abs_le.mp (hY.trans hδ)).1]
      have hST : S (k+1) ≤ 512*(3*T+4) := by
        dsimp only [S]; linarith only [hk, hYn, (abs_le.mp (hy0.trans hδ)).2]
      have hball : 1+(z (k+1)).2^2/ε+q ε (z (k+1)).1 ≤ B := by
        calc
          _ ≤ _ := coer _ _ hn' hX'
          _ ≤ 8*(A * Real.exp (S (k+1))) := by linarith
          _ ≤ B := by
            dsimp [B,budget,A]; rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hST) (by positivity)
      exact ⟨⟨hn',fromsq (by change q ε _ ≤ B; linarith [div_nonneg (sq_nonneg (z (k+1)).2) he.le]),
        fromsq (by linarith [cpos (z (k+1)).1])⟩,hp⟩
  exact fun k hk => (claim k hk).1

theorem window_estimate {ε B : ℝ} (z : ℕ → ℝ × ℝ) (he : 0 < ε)
    (normal : ∀ k, (z (k+1)).2 = (z k).2 + ε*(1-q ε (z k).1/2))
    (k L : ℕ) (hL : 0 < L) (hk : |(z k).2| ≤ B) (hend : |(z (k+L)).2| ≤ B) :
    |(∑ j ∈ Finset.range L, q ε (z (k+j)).1)/(L:ℝ)-2| ≤ 4*B/((L:ℝ)*ε) := by
  have tel (n : ℕ) : ε*(∑ j ∈ Finset.range n, q ε (z (k+j)).1) =
      2*((n:ℝ)*ε+(z k).2-(z (k+n)).2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, Nat.add_succ, normal, mul_add, ih]; ring
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have eqn : (∑ j ∈ Finset.range L, q ε (z (k+j)).1)/(L:ℝ)-2 =
       (2*((z k).2-(z (k+L)).2))/((L:ℝ)*ε) := by
    field_simp; linarith [tel L]
  rw [eqn,abs_div,abs_of_pos (mul_pos hl he),abs_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := abs_sub ((z k).2) ((z (k+L)).2)
  norm_num; linarith

end EoS.ClassA

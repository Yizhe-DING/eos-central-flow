module
public import EoS.R5FlatEntry

public section
noncomputable section
namespace EoS.R5.Flat.Cold
open Real

/-- A nonzero amplitude with a cold log-energy bound has a quantitative
lower bound. The nonzero hypothesis is needed because Lean sets log 0 = 0. -/
theorem amplitude_floor {ε E C θ X : ℝ} (he : 0 < ε) (hC : 0 ≤ C) (hx : X ≠ 0)
    (hE : E ≤ θ*log (1/ε))
    (hlog : ε*|log (|X|/sqrt ε)| ≤ C*ε*(1+E)) :
    sqrt ε*exp (-(C*(1+E))) ≤ |X| ∧
      exp (-C)*ε^(C*θ+(1/2:ℝ)) ≤ |X| := by
  have hd := sqrt_pos.mpr he
  have ratio := div_pos (abs_pos.mpr hx) hd
  have hL : |log (|X|/sqrt ε)| ≤ C*(1+E) := by
    apply (le_of_mul_le_mul_left ?_ he : |log (|X|/sqrt ε)| ≤ C*(1+E))
    linarith
  have h : -(C*(1+E)) ≤ log (|X|/sqrt ε) := by linarith [(abs_le.mp hL).1]
  have ex := exp_le_exp.mpr h
  rw [exp_log ratio] at ex
  have floor := (le_div_iff₀ hd).mp ex
  rw [mul_comm] at floor
  refine ⟨floor, le_trans ?_ floor⟩
  rw [rpow_add he,← sqrt_eq_rpow,show exp (-C)*(ε^(C*θ)*sqrt ε) =
    sqrt ε*(exp (-C)*ε^(C*θ)) by ring]
  apply mul_le_mul_of_nonneg_left _ hd.le
  rw [rpow_def_of_pos he,← exp_add,exp_le_exp,one_div,log_inv] at *
  nlinarith [mul_le_mul_of_nonneg_left hE hC]

/-- On a half-sized relative interval the real logarithm costs a factor two. -/
theorem small_log {r : ℝ} (h : |r| ≤ 1/2) : |log (1+r)| ≤ 2*|r| := by
  have hr := abs_le.mp h
  have hp : 0 < 1+r := by linarith
  have upper := log_le_sub_one_of_pos hp
  have lower := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at lower
  apply abs_le.mpr
  constructor
  · have inv_diff : (1+r)⁻¹-1 ≤ 2*|r| := by
      rw [show (1+r)⁻¹-1 = -r/(1+r) by field_simp; ring,div_le_iff₀ hp]
      nlinarith [neg_le_abs r,mul_nonneg (abs_nonneg r) (show 0 ≤ r+1/2 by linarith)]
    linarith
  · linarith [le_abs_self r,abs_nonneg r]

/-- Fixed N may depend on the cold log-energy constant and the allowed
entry depth, before the graph defect coefficient and the step size are
chosen. The multiplier can reverse sign. -/
theorem log_safe_order (C θ : ℝ) (hC : 0 ≤ C) :
    ∃ N : ℕ, C*θ+5/2 ≤ (N:ℝ) ∧ ∀ K : ℝ, 0 ≤ K →
      ∃ μ : ℝ, 0 < μ ∧ ∀ ε E X A X' : ℝ, 0 < ε → ε ≤ μ →
        X ≠ 0 → 1/2 ≤ |A| → E ≤ θ*log (1/ε) →
        ε*|log (|X|/sqrt ε)| ≤ C*ε*(1+E) → |X'-A*X| ≤ K*ε^N →
        X' ≠ 0 ∧ |(X'-A*X)/(A*X)| ≤ 2*K*exp C*ε^2 ∧
          |log (|X'|/sqrt ε)-log (|X|/sqrt ε)-log (abs A)| ≤ 4*K*exp C*ε^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (C*θ+5/2)
  refine ⟨N,hN.le,?_⟩
  intro K hK
  let Z := 2*K*exp C
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  let μ := min 1 (1/(2*(1+Z)))
  refine ⟨μ,by dsimp [μ]; positivity,?_⟩
  intro ε E X A X' he hsmall hx ha hE hlog herr
  have e1 : ε ≤ 1 := hsmall.trans (min_le_left _ _)
  have he2 : ε^2 ≤ ε := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr e1)]
  have AZ : Z*ε^2 ≤ 1/2 := by
    have small : ε*(2*(1+Z)) ≤ 1 := (le_div_iff₀ (by positivity)).mp
      (hsmall.trans (min_le_right _ _))
    nlinarith [mul_le_mul_of_nonneg_left he2 hZ]
  have habs : 0 < |A| := by linarith
  have hax : A*X ≠ 0 := mul_ne_zero (abs_pos.mp habs) hx
  let r := (X'-A*X)/(A*X)
  have floor := (amplitude_floor he hC hx hE hlog).2
  have pw : ε^N ≤ ε^2 * ε^(C*θ+(1/2:ℝ)) := by
    rw [← rpow_natCast,← rpow_natCast ε 2,← rpow_add he]
    apply rpow_le_rpow_of_exponent_ge he e1
    push_cast
    linarith
  have mult : ε^(C*θ+(1/2:ℝ)) ≤ exp C*|X| := by
    have n := mul_le_mul_of_nonneg_left floor (exp_pos C).le
    rwa [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul] at n
  have hr : |r| ≤ Z*ε^2 := by
    rw [show |r| = |X'-A*X|/(|A| * |X|) by simp [r,abs_div,abs_mul]]
    apply (div_le_iff₀ (mul_pos habs (abs_pos.mpr hx))).mpr
    calc
      _ ≤ K*(ε^2*(exp C*|X|)) := herr.trans
        (mul_le_mul_of_nonneg_left (pw.trans (mul_le_mul_of_nonneg_left mult (sq_nonneg _))) hK)
      _ ≤ _ := by
        dsimp [Z]
        nlinarith [mul_nonneg (show 0 ≤ K*ε^2*exp C*|X| by positivity)
          (show 0 ≤ 2*|A|-1 by linarith)]
  have hhalf := hr.trans AZ
  have addpos : 0 < 1+r := by linarith [(abs_le.mp hhalf).1]
  have prod : X' = (A*X)*(1+r) := by dsimp [r]; field_simp [hx,abs_pos.mp habs]; ring
  refine ⟨prod ▸ mul_ne_zero hax addpos.ne',hr,?_⟩
  have identity : log (|X'|/sqrt ε)-log (|X|/sqrt ε)-log |A| = log (1+r) := by
    rw [prod,abs_mul,abs_mul,abs_of_pos addpos,log_div (by positivity) (sqrt_pos.mpr he).ne',
      log_div (abs_pos.mpr hx).ne' (sqrt_pos.mpr he).ne',
      log_mul (mul_pos habs (abs_pos.mpr hx)).ne' addpos.ne',log_mul habs.ne' (abs_pos.mpr hx).ne']
    ring
  rw [identity]
  exact (small_log hhalf).trans (by dsimp [Z] at hr; linarith)

#print axioms amplitude_floor
#print axioms small_log
#print axioms log_safe_order

end EoS.R5.Flat.Cold

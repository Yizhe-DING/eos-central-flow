module
public import EoS.R5FlatCovarianceTube
public import EoS.R5FlatColdEnergy
@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Valley
open Finset
variable {m q : ℕ}

def transverse (D : Data m q) (y : Vec m) := ((slope D y)^2)⁻¹ • grad D.s y
def corrected (D : Data m q) (y : Vec m) := y - (D.s y-2) • transverse D y

/-- Deleting the sharpness-normal displacement cancels the entire x² intensity,
including cold excursions larger than the typical bounded-depth amplitude. -/
theorem step_identity (D : Data m q) (y y' : Vec m) (ε intensity : ℝ)
    (regular : 0 < slope D y) :
    let d := (slope D y)^2
    let e := y'-y+ε • grad (hV D) y+(intensity/2) • grad D.s y
    let a := D.s y'-D.s y-ε*b D y+d*intensity/2
    corrected D y'-corrected D y-ε • flowField D y =
      e-a • transverse D y-(D.s y'-2) • (transverse D y'-transverse D y) := by
  dsimp only
  simp only [corrected,flowField,sigma2,smul_sub,smul_neg,smul_smul,sub_smul,smul_sub]
  simp only [transverse,smul_smul]
  match_scalars <;> field_simp [regular.ne']
  ring

private theorem sum_comparison (dist err : ℕ → ℝ) (H : ℝ) (hH : 0 ≤ H) (n : ℕ)
    (nonneg : ∀ j ≤ n, 0 ≤ dist j) (herr : ∀ j < n, 0 ≤ err j)
    (step : ∀ j < n, dist (j+1) ≤ (1+H)*dist j + err j) :
    dist n ≤ Real.exp (n*H) * (dist 0+∑ j ∈ range n, err j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => nonneg j (hj.trans (Nat.le_succ n)))
      (fun j hj => herr j (hj.trans (Nat.lt_succ_self n)))
      (fun j hj => step j (hj.trans (Nat.lt_succ_self n)))
    have ne := nonneg n (Nat.le_succ n)
    have er := herr n (Nat.lt_succ_self n)
    have ex : 1+H ≤ Real.exp H := by linarith only [Real.add_one_le_exp H]
    have big : 1 ≤ Real.exp ((n:ℝ)*H+H) := Real.one_le_exp (by positivity)
    rw [Nat.cast_succ,add_mul,one_mul,sum_range_succ]
    calc
      dist (n+1) ≤ (1+H)*dist n+err n := step n (Nat.lt_succ_self n)
      _ ≤ Real.exp H * (Real.exp ((n:ℝ)*H)*(dist 0+∑ j ∈ range n, err j)) +
          Real.exp ((n:ℝ)*H+H)*err n := by
        exact add_le_add (mul_le_mul ex prev ne (Real.exp_pos H).le) (le_mul_of_one_le_left er big)
      _ = _ := by rw [Real.exp_add]; ring

theorem corrected_step_bound (D : Data m q) (y z : Vec m) (ε intensity : ℝ)
    (regular : 0 < slope D y) :
    ‖corrected D z-corrected D y-ε • flowField D y‖ ≤
      ‖z-y+ε • grad (hV D) y+(intensity/2) • grad D.s y‖ +
      |D.s z-D.s y-ε*b D y+(slope D y)^2*intensity/2| * ‖transverse D y‖ +
      |D.s z-2| * ‖transverse D z-transverse D y‖ := by
  rw [step_identity D y z ε intensity regular]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl) |>.trans_eq
    (by simp only [norm_smul,Real.norm_eq_abs])

private theorem physical_dist (D : Data m q) (y v : Vec m) :
    ‖y-v‖ ≤ ‖corrected D y-v‖+|D.s y-2| *‖transverse D y‖ := by
  have eqn : y-v = corrected D y-v+(D.s y-2) • transverse D y := by unfold corrected; abel
  calc
    ‖y-v‖ = ‖corrected D y-v+(D.s y-2) • transverse D y‖ := congrArg norm eqn
    _ ≤ _ := by simpa [norm_smul,Real.norm_eq_abs] using
      norm_add_le (corrected D y-v) ((D.s y-2) • transverse D y)

/-- Convert a sharpness bound and a weighted corrected-step estimate into
position tracking. The sum of the actual step weights enters only linearly.
The reference trajectory may be any sequence with the indicated Euler error. -/
theorem position_of_budget (D : Data m q) (y v : ℕ → Vec m) (weight : ℕ → ℝ)
    (n : ℕ) {ε K r : ℝ} (he : 0 ≤ ε) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (regular : ∀ j ≤ n, |D.s (y j)-2| ≤ r ∧ ‖transverse D (y j)‖ ≤ K)
    (hw : ∀ j < n, 0 ≤ weight j)
    (vel : ∀ j < n, ‖flowField D (y j)-flowField D (v j)‖ ≤ K*‖y j-v j‖)
    (refstep : ∀ j < n, ‖v (j+1)-v j-ε • flowField D (v j)‖ ≤ K*ε^2)
    (loc : ∀ j < n, ‖corrected D (y (j+1))-corrected D (y j)-ε • flowField D (y j)‖
      ≤ K*r*weight j) :
    ‖y n-v n‖ ≤ r*K + Real.exp (n*(ε*K)) *
      (‖corrected D (y 0)-v 0‖ + K*r*∑ j ∈ range n, weight j +
        n*(ε*K*(r*K)+K*ε^2)) := by
  let d := fun j => ‖corrected D (y j)-v j‖
  let err := fun j => K*r*weight j+(ε*K*(r*K)+K*ε^2)
  have pd (j : ℕ) (hj : j ≤ n) : ‖y j-v j‖ ≤ d j+r*K :=
    (physical_dist D (y j) (v j)).trans (add_le_add le_rfl (mul_le_mul
      (regular j hj).1 (regular j hj).2 (norm_nonneg _) hr))
  have hs (j : ℕ) (hj : j < n) : d (j+1) ≤ (1+ε*K)*d j+err j := by
    let a := corrected D (y j)-v j
    let b := ε • (flowField D (y j)-flowField D (v j))
    let c := corrected D (y (j+1))-corrected D (y j)-ε • flowField D (y j)
    let e := v (j+1)-v j-ε • flowField D (v j)
    have eqn : corrected D (y (j+1))-v (j+1) = a+b+c-e := by
      unfold a b c e; rw [smul_sub]; abel
    have nd : d (j+1) ≤ d j+‖b‖+‖c‖+‖e‖ := by
      change ‖corrected D (y (j+1))-v (j+1)‖ ≤ _
      rw [eqn]
      have q := norm_sub_le (a+b+c) e
      have u := norm_add_le (a+b) c
      have w := norm_add_le a b
      change ‖a+b+c-e‖ ≤ ‖a‖+‖b‖+‖c‖+‖e‖
      linarith only [q,u,w]
    have nb : ‖b‖ ≤ ε*(K*(d j+r*K)) := by
      dsimp [b]; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
      exact mul_le_mul_of_nonneg_left ((vel j hj).trans
        (mul_le_mul_of_nonneg_left (pd j hj.le) hK)) he
    have nc : ‖c‖ ≤ K*r*weight j := loc j hj
    have ne : ‖e‖ ≤ K*ε^2 := refstep j hj
    dsimp [err]
    linarith only [nd,nb,nc,ne]
  have en (j : ℕ) (hj : j < n) : 0 ≤ err j := by
    dsimp [err]; have := hw j hj; positivity
  have bd := sum_comparison d err (ε*K) (mul_nonneg he hK) n (fun j _ => norm_nonneg _) en hs
  have total : ∑ j ∈ range n, err j = K*r*∑ j ∈ range n, weight j + n*(ε*K*(r*K)+K*ε^2) := by
    simp [err,Finset.sum_add_distrib,Finset.mul_sum, mul_add]
  rw [total] at bd
  dsimp only [d] at bd
  exact (pd n le_rfl).trans (by dsimp only [d]; linarith only [bd])

#print axioms step_identity
#print axioms corrected_step_bound
#print axioms position_of_budget

end EoS.R5.Flat.Valley

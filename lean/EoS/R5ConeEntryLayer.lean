module
public import EoS.R5FlatStableStep

/- Target: separate the finite entry transient from the driven slaving error
   on an arbitrary controlled prefix. Progress: proofs below. Next: connect
   the slaving defect to Taylor bounds for the chosen map. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.EntryLayer

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]

/-- Initial mismatch transported by the successive stable linearizations. -/
def memory (A : ℕ → X →L[ℝ] X) (e : X) : ℕ → X
  | 0 => e
  | k+1 => A k (memory A e k)

theorem memory_bound (A : ℕ → X →L[ℝ] X) (e : X) {a : ℝ} (ha : 0 ≤ a)
    (n : ℕ) (contract : ∀ j < n, ‖A j‖ ≤ a) : ‖memory A e n‖ ≤ a^n * ‖e‖ := by
  induction n with
  | zero => simp [memory]
  | succ k ih =>
    have prev := ih (fun j hj => contract j (Nat.lt_succ_of_lt hj))
    exact ((A k).le_opNorm _).trans (by
      rw [pow_succ]
      calc _ ≤ a * (a^k * ‖e‖) :=
              mul_le_mul (contract k (Nat.lt_succ_self _)) prev (norm_nonneg _) ha
           _ = _ := by ring)

/-- If moving the reference stable graph and taking the true nonlinear normal
step produce a cubic local defect, then the part not due to the initial
mismatch stays cubic, uniformly in the length of the finite prefix. -/
theorem driven_bound (A : ℕ → X →L[ℝ] X) (w g : ℕ → X) {γ δ J : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hδ : 0 ≤ δ) (hJ : 0 ≤ J)
    (n : ℕ) (contract : ∀ j < n, ‖A j‖ ≤ 1-γ)
    (defect : ∀ j < n, ‖(w (j+1)-g (j+1)) - A j (w j-g j)‖ ≤ J*δ^3) :
    ‖(w n-g n) - memory A (w 0-g 0) n‖ ≤ J*δ^3/γ := by
  let e (k : ℕ) := w k-g k
  let v := memory A (e 0)
  change ‖e n-v n‖ ≤ _
  induction n with
  | zero => simp [v,memory]; positivity
  | succ k ih =>
    have prev := ih (fun j hj => contract j (Nat.lt_succ_of_lt hj))
      (fun j hj => defect j (Nat.lt_succ_of_lt hj))
    have step : e (k+1)-v (k+1) = (e (k+1)-A k (e k)) + A k (e k-v k) := by
      change e (k+1)- A k (v k) = _
      simp only [map_sub]
      abel
    rw [step]
    calc
      _ ≤ ‖e (k+1)-A k (e k)‖+‖A k (e k-v k)‖ := norm_add_le _ _
      _ ≤ J*δ^3+(1-γ)*(J*δ^3/γ) := add_le_add (defect k (Nat.lt_succ_self _))
        (((A k).le_opNorm _).trans (mul_le_mul (contract k (Nat.lt_succ_self _))
          prev (norm_nonneg _) (by linarith)))
      _ = _ := by field_simp; ring

/-- Stable Lipschitz scale Jδ and entry mismatch at most Bδ² give an
O(δ³) total tangential error, even if the first pair does not cancel. The
right side is independent of the horizon and works also for γ=1. -/
theorem tangent_sum (A : ℕ → X →L[ℝ] X) (e : X) (t : ℕ → Y)
    {γ δ B J : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hδ : 0 ≤ δ)
    (hJ : 0 ≤ J) (entry : ‖e‖ ≤ B*δ^2)
    (n : ℕ) (contract : ∀ j < n, ‖A j‖ ≤ 1-γ)
    (obs : ∀ j < n, ‖t j‖ ≤ J*δ*‖memory A e j‖) :
    ∑ j ∈ Finset.range n, ‖t j‖ ≤ J*B*δ^3/γ := by
  have ha : 0 ≤ 1-γ := by linarith
  have g : (∑ j ∈ Finset.range n, (1-γ)^j) ≤ 1/γ := by
    have eqn : (∑ j ∈ Finset.range n, (1-γ)^j)*γ = 1-(1-γ)^n := by
      clear contract obs
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ,add_mul,ih,pow_succ]; ring
    exact (le_div_iff₀ hγ).mpr (by linarith [pow_nonneg ha n])
  have coeff : 0 ≤ J*δ*‖e‖ := by positivity
  calc
    _ ≤ ∑ j ∈ Finset.range n, (J*δ*‖e‖)*(1-γ)^j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have m := memory_bound A e ha j (fun i hi => contract i (hi.trans hj'))
      calc
        _ ≤ J*δ*‖memory A e j‖ := obs j hj'
        _ ≤ J*δ*((1-γ)^j*‖e‖) := mul_le_mul_of_nonneg_left m (by positivity)
        _ = _ := by ring
    _ = (J*δ*‖e‖)*(∑ j ∈ Finset.range n, (1-γ)^j) := (Finset.mul_sum ..).symm
    _ ≤ (J*δ*‖e‖)*(1/γ) := mul_le_mul_of_nonneg_left g coeff
    _ ≤ (J*δ*(B*δ^2))*(1/γ) := by gcongr
    _ = _ := by ring

/-- The portion of the rescaled sharpness (or any Lipschitz rescaled
observation) contributed by the entry transient is quadratic in δ. -/
theorem scaled_sum {n : ℕ} (t : ℕ → Y) {δ C L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (budget : ∑ j ∈ Finset.range n, ‖t j‖ ≤ C*δ^3)
    {du : ℝ} (obs : |du| ≤ L*(∑ j ∈ Finset.range n, ‖t j‖)/δ) :
    |du| ≤ L*C*δ^2 := by
  apply obs.trans
  apply (div_le_iff₀ hδ).mpr
  calc
    _ ≤ L*(C*δ^3) := mul_le_mul_of_nonneg_left budget hL
    _ = _ := by ring

#print axioms memory_bound
#print axioms driven_bound
#print axioms tangent_sum
#print axioms scaled_sum
end EoS.R5.Cone.EntryLayer

module
public import EoS.R5ConeCoupledPhysical

/- Goal: full normal covariance and cone containment for the stable-coupled
   true gradient orbit. Progress: retain the stable component at every step.
   Next: apply the same order estimates in the general moving model. -/
@[expose] public section
noncomputable section
namespace EoS.R5.CoupledPolynomial
open R3.Action R4.Action

/-- The stable component stays uniformly O(ε) for the *entire* true orbit,
    including its arbitrary O(ε) entry. This gives a width for its slaved
    cone at every slow time. -/
theorem true_confinement (φ ψ a D b T B M : ℝ) (hT : 0 ≤ T) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E : ℝ, 0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M →
    ∀ p : Point, |p.1.1| = Real.sqrt ε*Real.exp (-E) → |p.1.2| ≤ B*Real.sqrt ε → |p.2| ≤ B*ε →
    ∀ k : ℕ, (k:ℝ)*ε ≤ T →
      let z := (trueStep φ ψ a D b ε)^[k] p
      |z.1.1|+|z.1.2| ≤ C*Real.sqrt ε ∧ |z.2| ≤ C*ε ∧ |z.2| ≤ C*(ε+z.1.1^2) := by
  obtain ⟨A,μ,hA,hμ,law⟩ := true_drift_tracking φ ψ a D b T B M hT hB hM
  let C := A+B+|a| *A^2+|b|
  have ac : A ≤ C := by dsimp [C]; linarith [mul_nonneg (abs_nonneg a) (sq_nonneg A),abs_nonneg b]
  have cp := hA.trans_le ac
  refine ⟨C,μ,cp,hμ,?_⟩
  intro ε E he hm hE hem p hx hy hw k hk z
  have position (i : ℕ) (hi : (i:ℝ)*ε ≤ T) := (law ε E he hm hE hem p hx hy hw i hi).2.1
  have yb : |z.1.1|+|z.1.2| ≤ C*Real.sqrt ε := (position k hk).trans (mul_le_mul_of_nonneg_right ac (Real.sqrt_nonneg _))
  have wb : |z.2| ≤ C*ε := by
    change |((trueStep φ ψ a D b ε)^[k] p).2| ≤ _
    cases k with
    | zero => exact hw.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [mul_nonneg (abs_nonneg a) (sq_nonneg A),abs_nonneg b]) he.le)
    | succ k =>
      have hi := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) he.le).trans hk
      let prev := (trueStep φ ψ a D b ε)^[k] p
      have xx : |prev.1.1| ≤ A*Real.sqrt ε := (le_add_of_nonneg_right (abs_nonneg _)).trans (position k hi)
      have xx2 := pow_le_pow_left₀ (abs_nonneg _) xx 2
      rw [sq_abs,mul_pow,Real.sq_sqrt he.le] at xx2
      rw [Function.iterate_succ_apply',true_step_eq]
      change |-a*prev.1.1^2-ε*b| ≤ _
      have tri := abs_sub (-a*prev.1.1^2) (ε*b)
      rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg prev.1.1),abs_mul ε b,abs_of_pos he] at tri
      dsimp [C]
      nlinarith only [tri,mul_le_mul_of_nonneg_left xx2 (abs_nonneg a),mul_nonneg hB he.le,mul_nonneg hA.le he.le]
  exact ⟨yb,wb,wb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) cp.le)⟩

private theorem mixed {x w C t α β u v : ℝ} (hc : 0 ≤ C) (ht : 0 ≤ t) (h1 : t ≤ 1)
    (hx : |x| ≤ C*t) (hw : |w| ≤ C*t^2)
    (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |(α*x+β*w)*(u*x+v*w)-(α*u)*x^2| ≤ 3*C^2*t^3 := by
  have hXW := mul_le_mul hx hw (abs_nonneg _) (by positivity)
  have hWW := pow_le_pow_left₀ (abs_nonneg _) hw 2
  have h3 := pow_le_pow_of_le_one ht h1 (show 3 ≤ 4 by decide)
  have prod {r s : ℝ} (r1 : |r| ≤ 1) (s1 : |s| ≤ 1) : |r*s| ≤ 1 := by
    rw [abs_mul]; simpa using mul_le_mul r1 s1 (abs_nonneg _) zero_le_one
  have cross {r : ℝ} (hr : |r| ≤ 1) : |r*(x*w)| ≤ C^2*t^3 := by
    rw [abs_mul,abs_mul]
    have h := mul_le_mul_of_nonneg_right hr (mul_nonneg (abs_nonneg x) (abs_nonneg w))
    nlinarith only [h,hXW]
  have st : |(β*v)*w^2| ≤ C^2*t^3 := by
    rw [abs_mul (β*v) (w^2),abs_of_nonneg (sq_nonneg w)]
    have h := mul_le_mul_of_nonneg_right (prod hβ hv) (sq_nonneg w)
    nlinarith only [h,hWW,mul_le_mul_of_nonneg_left h3 (sq_nonneg C),sq_abs w]
  rw [show (α*x+β*w)*(u*x+v*w)-(α*u)*x^2 = (α*v)*(x*w) + (β*u)*(x*w) + (β*v)*w^2 by ring]
  linarith only [abs_add_le ((α*v)*(x*w)+(β*u)*(x*w)) ((β*v)*w^2),abs_add_le ((α*v)*(x*w)) ((β*u)*(x*w)),cross (prod hα hv),cross (prod hβ hu),st]

/-- Window covariance for the complete two-dimensional footpoint normal
    vector (x,w). Coordinatewise bounds on test vectors even allow the
    whole unit square. Both mixed terms retain their proper sign. -/
theorem true_full_covariance (φ ψ a D b T B M : ℝ) (hT : 0 ≤ T) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E : ℝ, 0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M →
    ∀ p : Point, |p.1.1| = Real.sqrt ε*Real.exp (-E) → |p.1.2| ≤ B*Real.sqrt ε → |p.2| ≤ B*ε →
    ∀ k L : ℕ, 0 < L → ((k+L:ℕ):ℝ)*ε ≤ T → ∀ α β u v : ℝ,
      |α| ≤ 1 → |β| ≤ 1 → |u| ≤ 1 → |v| ≤ 1 →
      let z (i : ℕ) := (trueStep φ ψ a D b ε)^[i] p
      let moment := ∑ j ∈ Finset.range L,
        (α*(z (k+j)).1.1+β*(z (k+j)).2)*(u*(z (k+j)).1.1+v*(z (k+j)).2)
      |moment/((L:ℝ)*ε)-2*α*u| ≤ C*(Real.sqrt ε+1/((L:ℝ)*Real.sqrt ε)) := by
  obtain ⟨A,μ,hA,hμ,hpos⟩ := true_confinement φ ψ a D b T B M hT hB hM
  obtain ⟨K,ν,hK,hν,hcov⟩ := true_covariance φ ψ a D b T B M hT hB hM
  refine ⟨3*A^2+K,min μ (min ν 1),by positivity,lt_min hμ (lt_min hν zero_lt_one),?_⟩
  intro ε E he hm hE hem p hx hy hw k L hL hk α β u v hα hβ hu hv z moment
  let t := Real.sqrt ε
  have ht : 0 < t := Real.sqrt_pos.mpr he
  have t2 : t^2=ε := Real.sq_sqrt he.le
  have t1 : t ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,(hm.trans ((min_le_right ..).trans (min_le_right ..))).trans (by norm_num)⟩
  have cov := hcov ε E he (hm.trans ((min_le_right ..).trans (min_le_left ..))) hE hem p hx hy hw k L hL hk
  let θ (j : ℕ) := α*(z (k+j)).1.1+β*(z (k+j)).2
  let ω (j : ℕ) := u*(z (k+j)).1.1+v*(z (k+j)).2
  let x (j : ℕ) := (z (k+j)).1.1
  let r (j : ℕ) := θ j*ω j-(α*u)*(x j)^2
  have each (j : ℕ) (hj : j ∈ Finset.range L) : |r j| ≤ 3*A^2*t^3 := by
    have ji : (k+j:ℕ) ≤ k+L := Nat.add_le_add_left (Finset.mem_range.mp hj).le k
    have h := hpos ε E he (hm.trans (min_le_left ..)) hE hem p hx hy hw (k+j)
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ji) he.le).trans hk)
    apply mixed hA.le ht.le t1 ((le_add_of_nonneg_right (abs_nonneg _)).trans h.1) _ hα hβ hu hv
    rw [t2]; exact h.2.1
  let xx := ∑ j ∈ Finset.range L, (x j)^2
  let rem := ∑ j ∈ Finset.range L, r j
  have split : moment = rem+(α*u)*xx := by dsimp [moment,rem,r,xx,θ,ω,x]; rw [Finset.sum_sub_distrib,Finset.mul_sum]; ring
  have budget := (Finset.abs_sum_le_sum_abs r (Finset.range L)).trans (Finset.sum_le_sum each)
  have lp : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have normalized : |rem/((L:ℝ)*ε)| ≤ 3*A^2*t := by
    rw [abs_div,abs_of_pos (mul_pos lp he),div_le_iff₀ (mul_pos lp he)]
    change |rem| ≤ _
    simpa [t2,pow_succ,mul_assoc,mul_comm,mul_left_comm,rem] using budget
  have scalar : |(α*u)*(xx/((L:ℝ)*ε)-2)| ≤ K/((L:ℝ)*t) := by
    have coef := mul_le_mul hα hu (abs_nonneg _) zero_le_one
    rw [←abs_mul,one_mul] at coef
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right coef (abs_nonneg _)).trans (by simpa [xx,x,t] using cov)
  rw [split,show (rem+(α*u)*xx)/((L:ℝ)*ε)-2*α*u = rem/((L:ℝ)*ε)+(α*u)*(xx/((L:ℝ)*ε)-2) by ring]
  have hdiv : 0 ≤ 1/((L:ℝ)*t) := by positivity
  change _ ≤ (3*A^2+K)*(t+1/((L:ℝ)*t))
  rw [div_eq_mul_one_div K] at scalar
  nlinarith only [abs_add_le (rem/((L:ℝ)*ε)) ((α*u)*(xx/((L:ℝ)*ε)-2)),normalized,scalar,mul_nonneg hK.le ht.le,mul_nonneg (sq_nonneg A) hdiv]

#print axioms true_confinement
#print axioms true_full_covariance
end EoS.R5.CoupledPolynomial

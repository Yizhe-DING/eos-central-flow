module

public import EoS.R3Data

@[expose] public section
noncomputable section
namespace EoS.R3
open EoS.Sliding (Point)

/-- The normal increment controls the cumulative transverse square. The same
quantity controls the discrepancy in the tangential coordinate. -/
theorem transport {A : ℝ → ℝ} (hA : Good A) {ε S : ℝ} (he : 0 < ε) (hS : 4 ≤ S)
    (p : Point) (hn : p.x ≠ 0) (hr : |p.r| ≤ 1/32) (hx : |p.x| ≤ 1/32)
    (hb : 0 ≤ 1+p.z) (hbS : 1+p.z ≤ S) (hes : ε*S ≤ 1/64) :
    let n := next A ε p
    n.x ≠ 0 ∧ |n.r| ≤ 1/8 ∧
    ε+p.x^2 ≤ (1+16*S)*ε - 8*(n.r-p.r) ∧
    |n.z-p.z-ε| ≤ |p.r| *(S+4)*(ε+p.x^2) := by
  dsimp only
  let a := A p.z
  let d := deriv A p.z
  have ha := hA.2 p.z
  change 1/2 ≤ a ∧ a ≤ 2 ∧ |d| ≤ 1 at ha
  have har : |a*p.r| ≤ 1/16 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ a)]
    exact (mul_le_mul ha.2.1 hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hc : 1/8 ≤ a*(1/2+a*p.r) ∧ a*(1/2+a*p.r) ≤ 2 := by
    constructor
    · nlinarith only [mul_le_mul ha.1 (show 1/4 ≤ 1/2+a*p.r by linarith [(abs_le.mp har).1])
        (by norm_num : (0:ℝ) ≤ 1/4) (by linarith : 0 ≤ a)]
    · nlinarith only [mul_le_mul ha.2.1 (show 1/2+a*p.r ≤ 1 by linarith [(abs_le.mp har).2])
        (show 0 ≤ 1/2+a*p.r by linarith [(abs_le.mp har).1]) (by norm_num : (0:ℝ) ≤ 2)]
  have hs := mul_le_mul_of_nonneg_right hc.1 (sq_nonneg p.x)
  have hs' := mul_le_mul_of_nonneg_right hc.2 (sq_nonneg p.x)
  have hx2 := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have hab : a*(ε*(1+p.z)) ≤ 2*(ε*S) := mul_le_mul ha.2.1
    (mul_le_mul_of_nonneg_left hbS he.le) (by positivity) (by norm_num)
  have hab0 : 0 ≤ a*(ε*(1+p.z)) := mul_nonneg (by linarith) (mul_nonneg he.le hb)
  have hnr : (next A ε p).r = p.r+a*(ε*(1+p.z))-a*(1/2+a*p.r)*p.x^2 := by
    dsimp [next,a]; ring
  have hal := abs_le.mp har
  have hfac : 0 < 1+a*p.r+(a*p.r)^2 := by nlinarith [sq_nonneg (a*p.r)]
  have hnx : (next A ε p).x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hfac.ne') hn
  refine ⟨hnx, ?_, ?_, ?_⟩
  · rw [hnr]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hr).1], by linarith [(abs_le.mp hr).2, sq_nonneg p.x]⟩
  · rw [hnr]
    linarith
  · have hbnd : |d*(1+p.z)+a| ≤ S+2 := calc
      _ ≤ |d*(1+p.z)| +|a| := abs_add_le _ _
      _ ≤ S+2 := by
        rw [abs_mul, abs_of_nonneg hb, abs_of_nonneg (by linarith : 0 ≤ a)]
        linarith only [mul_le_mul ha.2.2 hbS hb (by norm_num : (0:ℝ) ≤ 1),ha.2.1]
    have hcoef : |d*(1+2*a*p.r)/2| ≤ 1 := by
      rw [abs_div,abs_mul,abs_of_nonneg (by nlinarith only [hal.1] : 0 ≤ 1+2*a*p.r)]
      norm_num
      nlinarith only [mul_le_mul ha.2.2 (show 1+2*a*p.r ≤ 2 by nlinarith only [hal.2])
        (show 0 ≤ 1+2*a*p.r by nlinarith only [hal.1]) (by norm_num : (0:ℝ) ≤ 1)]
    rw [show (next A ε p).z-p.z-ε =
        p.r*(ε*(d*(1+p.z)+a)-(d*(1+2*a*p.r)/2)*p.x^2) by dsimp [next,d,a]; ring,abs_mul,mul_assoc (|p.r|) (S+4)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul (d*(1+2*a*p.r)/2),abs_of_nonneg he.le,abs_of_nonneg (sq_nonneg p.x)]
    nlinarith only [mul_le_mul_of_nonneg_left hbnd he.le,
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg p.x),he.le,
      mul_nonneg (sq_nonneg p.x) (show 0 ≤ S+3 by linarith)]

end EoS.R3

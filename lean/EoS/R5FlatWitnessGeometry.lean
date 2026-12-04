module

public import EoS.R5FlatStatement
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

public section
noncomputable section
namespace EoS.R5.Flat.Witness
open scoped ContDiff

theorem axis_component (y : Vec 2) (z : Vec 3) :
    inner ℝ (axis y) z = Real.cos (y 1)*z 0+Real.sin (y 1)*z 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [axis,vec3,dotProduct,Fin.sum_univ_succ]
  ring

theorem stable_one_component (y : Vec 2) (z : Vec 3) :
    inner ℝ (stableOne y) z = -Real.sin (y 1)*z 0+Real.cos (y 1)*z 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [stableOne,vec3,dotProduct,Fin.sum_univ_succ]
  ring

theorem stable_two_component (z : Vec 3) : inner ℝ stableTwo z = z 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [stableTwo,vec3,dotProduct,Fin.sum_univ_succ]

@[simp] theorem frame_aa (y : Vec 2) : inner ℝ (axis y) (axis y) = 1 := by
  rw [axis_component]; dsimp [axis,vec3]
  nlinarith only [Real.sin_sq_add_cos_sq (y 1)]
@[simp] theorem frame_ww (y : Vec 2) : inner ℝ (stableOne y) (stableOne y) = 1 := by
  rw [stable_one_component]; dsimp [stableOne,vec3]
  nlinarith only [Real.sin_sq_add_cos_sq (y 1)]
@[simp] theorem frame_uu : inner ℝ stableTwo stableTwo = 1 := by rw [stable_two_component]; rfl
@[simp] theorem frame_aw (y : Vec 2) : inner ℝ (axis y) (stableOne y) = 0 := by
  rw [axis_component]; dsimp [stableOne,vec3]; ring
@[simp] theorem frame_wa (y : Vec 2) : inner ℝ (stableOne y) (axis y) = 0 := by
  rw [real_inner_comm,frame_aw]
@[simp] theorem frame_ua (y : Vec 2) : inner ℝ stableTwo (axis y) = 0 := by rw [stable_two_component]; rfl
@[simp] theorem frame_uw (y : Vec 2) : inner ℝ stableTwo (stableOne y) = 0 := by rw [stable_two_component]; rfl
@[simp] theorem frame_au (y : Vec 2) : inner ℝ (axis y) stableTwo = 0 := by rw [real_inner_comm,frame_ua]
@[simp] theorem frame_wu (y : Vec 2) : inner ℝ (stableOne y) stableTwo = 0 := by rw [real_inner_comm,frame_uw]

theorem frame_coordinates (y : Vec 2) (z : Vec 3) :
    inner ℝ (axis y) z • axis y + inner ℝ (stableOne y) z • stableOne y +
      inner ℝ stableTwo z • stableTwo = z := by
  rw [axis_component,stable_one_component,stable_two_component]
  ext i
  fin_cases i
  · dsimp [axis,stableOne,stableTwo,vec3]
    linear_combination z 0 * Real.sin_sq_add_cos_sq (y 1)
  · dsimp [axis,stableOne,stableTwo,vec3]
    linear_combination z 1 * Real.sin_sq_add_cos_sq (y 1)
  · simp [axis,stableOne,stableTwo,vec3]

theorem witness_sharp_lower (y : Vec 2) : 5/3 ≤ sharp y := by
  unfold sharp
  nlinarith only [sq_nonneg (y 0+1/2+(y 1)/2),sq_nonneg (y 1-1/3)]

private theorem scalar_well (s p x w u : ℝ) (hs : 5/3 ≤ s) (hp : 0 ≤ p) :
    x^2/3 +(w+x^2/4)^2/4+3*(u+x^2/12)^2/4 ≤
      s*x^2/2 + w^2/4 + 3*u^2/4 + x^3/10 + p*x^4 + x^2*(w+u)/8 + x^6 := by
  have hw : 1/3 ≤ s/2 + x/10 + (p-1/48)*x^2 + x^4 := by
    nlinarith only [hs,mul_nonneg hp (sq_nonneg x),sq_nonneg (x*x-1/4),sq_nonneg (x+1),sq_nonneg x]
  nlinarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg x)]

theorem potential_valley (p : ℝ) (hp : 0 ≤ p) (y : Vec 2) (ξ : Vec 3) :
    0 ≤ potential p (y,ξ) ∧ (potential p (y,ξ) = 0 ↔ ξ = 0) := by
  let x := inner ℝ (axis y) ξ
  let w := inner ℝ (stableOne y) ξ
  let u := inner ℝ stableTwo ξ
  have lower := scalar_well (sharp y) p x w u (witness_sharp_lower y) hp
  change _ ≤ potential p (y,ξ) at lower
  refine ⟨le_trans (by positivity) lower,?_,?_⟩
  · intro h
    rw [h] at lower
    have hx : x=0 := by
      nlinarith only [lower,sq_nonneg x,sq_nonneg (w+x^2/4),sq_nonneg (u+x^2/12)]
    rw [hx] at lower
    norm_num at lower
    have hw : w=0 := by nlinarith only [lower,sq_nonneg u,sq_nonneg w]
    have hu : u=0 := by nlinarith only [lower,sq_nonneg u,sq_nonneg w]
    have dec := frame_coordinates y ξ
    change x • _ + w • _ + u • _ = ξ at dec
    simpa [hx,hw,hu] using dec.symm
  · rintro rfl; simp [potential]

theorem potential_smooth (p : ℝ) : ContDiff ℝ ∞ (potential p) := by
  unfold potential sharp
  simp only [axis_component,stable_one_component,stable_two_component]
  fun_prop

theorem tilt_smooth : ContDiff ℝ ∞ tilt := by
  unfold tilt
  simp only [axis_component,stable_one_component,stable_two_component]
  fun_prop

#print axioms frame_coordinates
#print axioms potential_valley
#print axioms potential_smooth
#print axioms tilt_smooth

end EoS.R5.Flat.Witness

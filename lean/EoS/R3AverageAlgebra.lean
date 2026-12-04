module

public import EoS.R3AveragingStatement
public import EoS.R3Action

@[expose] public section
noncomputable section
namespace EoS.R3.Action

/-- Conversion between the canonical action with momentum A*r/δ and the
normalized action with momentum r/δ. -/
theorem state_scale (A : ℝ → ℝ) (hA : Good A) (ε : ℝ) (p : EoS.Sliding.Point)
    (hb : 0 < 1+p.z) :
    stateArea A ε p = A p.z*envF (1+p.z) (Real.log (|p.x|/Real.sqrt ε)) (p.r/Real.sqrt ε) := by
  let a := A p.z
  let b := 1+p.z
  let l := Real.log (|p.x|/Real.sqrt ε)
  let u := p.r/Real.sqrt ε
  have ha : 0 < a := by have := (hA.2 p.z).1; dsimp [a]; linarith
  have hs : 0 < a^2*b := mul_pos (sq_pos_of_pos ha) hb
  have cen : center (a^2*b) (a^2) = center b 1 := by
    unfold center
    congr 2
    field_simp
  have hv : V (a^2*b) (a^2) l = a^2*V b 1 l := by dsimp [V]; ring
  change area (a^2*b) (a^2) ((a*p.r/Real.sqrt ε)^2/2 + V (a^2*b) (a^2) l) =
    a*area b 1 (u^2/2+V b 1 l)
  rw [(scaling _ _ hs (sq_pos_of_pos ha)).2.2, (scaling _ _ hb (by norm_num)).2.2,
    hv,cen, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,
    show a*p.r/Real.sqrt ε = a*u by dsimp [u]; ring]
  have rat : ((a*u)^2/2 + a^2*V b 1 l)/(a^2*b) = (u^2/2+V b 1 l)/b := by
    field_simp
  rw [rat,mul_assoc]

/-- Compact seed bound, including the low energy endpoint E=0. -/
theorem seed_F_bound (M : ℝ) (hM : 0 ≤ M) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ E : ℝ, 0 ≤ E → E ≤ M → |envF 1 (-E) 0| ≤ U := by
  let c := center 1 1
  let R := 2*(M+1+|c|+2)
  let U := (2*R*Real.sqrt (2*(M+1)))/Real.pi+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hU : 1 ≤ U := by dsimp [U]; linarith [div_nonneg (mul_nonneg (by positivity : 0 ≤ 2*R)
    (Real.sqrt_nonneg (2*(M+1)))) Real.pi_pos.le]
  refine ⟨U,hU,?_⟩
  intro E he hem
  let H := V 1 1 (-E)
  have he1 := Real.exp_le_one_iff.mpr (by linarith : 2*(-E) ≤ 0)
  have hH : 0 ≤ H ∧ H ≤ M+1 := by dsimp [H,V]; constructor <;> linarith [Real.exp_pos (2*(-E))]
  have hrad : radius (H+c) ≤ R := by
    dsimp [radius,R]
    have ha := abs_add_le H c
    rw [abs_of_nonneg hH.1] at ha
    linarith
  have rpos : 0 ≤ radius (H+c) := by unfold radius; positivity
  have val (v : ℝ) : 0 ≤ V 1 1 v := by
    by_cases h : 0 ≤ v
    · have hpol := pow_le_pow_left₀ (by linarith : 0 ≤ v+1) (Real.add_one_le_exp v) 2
      unfold V
      rw [two_mul v,Real.exp_add]
      nlinarith [sq_nonneg (v-1)]
    · unfold V
      linarith [Real.exp_pos (2*v)]
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := c-radius (H+c)) (b := c+radius (H+c))
    (f := fun l => Real.sqrt (2*(H-V 1 1 l)))
    (C := Real.sqrt (2*(M+1))) (fun l _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith [val l]))
  simp only [Real.norm_eq_abs] at bound
  unfold envF area
  change |(∫ l in _.._, Real.sqrt (2*((0:ℝ)^2/2+H-V 1 1 l)))/Real.pi| ≤ U
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div,zero_add,div_one,abs_div,abs_of_pos Real.pi_pos]
  change |(∫ l in (c-radius (H+c))..(c+radius (H+c)), Real.sqrt (2*(H-V 1 1 l)))|/Real.pi ≤ U
  rw [show (c+radius (H+c))-(c-radius (H+c))=2*radius (H+c) by ring,
    abs_of_nonneg (by positivity : 0 ≤ 2*radius (H+c))] at bound
  apply (div_le_iff₀ Real.pi_pos).mpr
  dsimp [U]
  rw [add_mul,div_mul_cancel₀ _ Real.pi_pos.ne']
  nlinarith only [bound,mul_le_mul_of_nonneg_right hrad (Real.sqrt_nonneg (2*(M+1))),Real.pi_pos]

/-- Algebra of the three independent Taylor defects. Subscripts 0 and 1
refer to the old and new states; h is the action's energy derivative. -/
theorem corrected_step_bound {F₀ F₁ C₀ C₁ D₀ D₁ P h f q u t a a' w j B L Q : ℝ}
    (ht : 0 < t) (ha : 1/2 ≤ a) (ha2 : a ≤ 2) (ha' : 1/2 ≤ a')
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hf : |f| ≤ Q)
    (ha_diff : |a'-a| ≤ B*t^2) (hw : |w-1| ≤ B*t) (hj : |j-a^2*u^2/2| ≤ B*t)
    (hP : |P| ≤ L) (hh : |h| ≤ L) (hC : |C₁| ≤ L) (hD : |D₁| ≤ L)
    (h₁ : |F₁-F₀-t^2*(w*P+h*(-f*j+u*(-a^2*u*q)+a^2*(q*u^2+f^2)/2))| ≤ L*t^3)
    (h₂ : |C₁-C₀+t*a*P| ≤ L*t^2)
    (h₃ : |D₁-D₀-t*a*h*((q+f)*u^2-f^2)/2| ≤ L*t^2) :
    |(F₁+t*(a'*D₁+C₁/a'))-(F₀+t*(a*D₀+C₀/a))| ≤
      L*(5+6*B+B*Q)*t^3 := by
  have hap : 0 < a := by linarith
  have hap' : 0 < a' := by linarith
  have hi : |1/a| ≤ 2 := by rw [abs_of_pos (by positivity : 0 < 1/a), div_le_iff₀ hap]; linarith
  have ha_abs : |a| ≤ 2 := by rwa [abs_of_pos hap]
  have hid : 1/a'-1/a = -(a'-a)/(a*a') := by field_simp; ring
  have inv : |1/a'-1/a| ≤ 4*B*t^2 := by
    rw [hid,abs_div,abs_neg,abs_of_pos (mul_pos hap hap'),div_le_iff₀ (mul_pos hap hap')]
    have quarter := mul_le_mul ha ha' (by norm_num) hap.le
    nlinarith only [ha_diff,mul_nonneg (by nlinarith only [quarter] : 0 ≤ 4*a*a'-1)
      (mul_nonneg hB (sq_nonneg t))]
  let e1 := F₁-F₀-t^2*(w*P+h*(-f*j+u*(-a^2*u*q)+a^2*(q*u^2+f^2)/2))
  let e2 := C₁-C₀+t*a*P
  let e3 := D₁-D₀-t*a*h*((q+f)*u^2-f^2)/2
  have algebra : (F₁+t*(a'*D₁+C₁/a'))-(F₀+t*(a*D₀+C₀/a)) =
      e1+t*(1/a)*e2+t*a*e3+t^2*(w-1)*P-t^2*(j-a^2*u^2/2)*f*h+
      t*(a'-a)*D₁+t*(1/a'-1/a)*C₁ := by
    dsimp [e1,e2,e3]
    field_simp
    ring
  have t2e : 0 ≤ L*t^2 := by positivity
  have hq : 0 ≤ Q := (abs_nonneg _).trans hf
  rw [algebra]
  calc
    _ ≤ |e1|+t*|1/a| * |e2|+t*|a| * |e3|+t^2*|w-1| * |P|+
        t^2*|j-a^2*u^2/2| * |f| * |h|+t*|a'-a| * |D₁|+t*|1/a'-1/a| * |C₁| := by
        grw [abs_add_le, abs_add_le, abs_sub, abs_add_le, abs_add_le, abs_add_le]
        simp only [abs_mul, abs_of_pos ht, abs_pow, le_refl]
    _ ≤ L*t^3+t*2*(L*t^2)+t*2*(L*t^2)+t^2*(B*t)*L+
        t^2*(B*t)*Q*L+t*(B*t^2)*L+t*(4*B*t^2)*L := by
        gcongr
    _ = _ := by ring

end EoS.R3.Action

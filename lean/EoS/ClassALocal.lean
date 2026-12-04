module

public import EoS.ClassAData

@[expose] public section
noncomputable section
namespace EoS.ClassA

/-- GD on the loss, including the derivative of the variable quartic coefficient. -/
theorem step_eq (D : Coeff) (ε x y : ℝ) :
    step D ε (x,y) =
      (-(1 + (y + D.a*x + x^2*(4*D.psi x + x*deriv D.psi x)))*x,
       y + ε - x^2/2) := by
  have psi' : HasDerivAt D.psi (deriv D.psi x) x :=
    (D.smooth.differentiable (by simp)).differentiableAt.hasDerivAt
  have dx := ((((((hasDerivAt_id x).pow 2).const_mul (2+y)).div_const 2).add
    ((((hasDerivAt_id x).pow 3).const_mul D.a).div_const 3)).add
    (((hasDerivAt_id x).pow 4).mul psi')).sub_const (ε*y)
  have dy := (((((((hasDerivAt_id y).const_add 2).mul_const (x^2)).div_const 2).add_const
    (D.a*x^3/3)).add_const (x^4*D.psi x))).sub ((hasDerivAt_id y).const_mul ε)
  change HasDerivAt (fun v => loss D ε v y) _ x at dx
  change HasDerivAt (loss D ε x) _ y at dy
  simp only [step, dx.deriv, dy.deriv]
  change (x-_, y-_) = _
  congr 1 <;> (try simp only [Pi.pow_apply, id_eq]) <;> ring

theorem step_y (D : Coeff) {ε : ℝ} (he : ε ≠ 0) (x y : ℝ) :
    (step D ε (x,y)).2 = y + ε*(1-q ε x/2) := by
  rw [step_eq]
  dsimp [q]
  field_simp
  ring

/-- A nonzero cubic and a nonconstant quartic coefficient. -/
def exampleCoeff : Coeff where
  a := 1
  psi := fun x => x/8
  smooth := by fun_prop
  cubic := by norm_num
  remainder := by
    intro x h
    have d := ((hasDerivAt_id x).div_const 8).deriv
    change deriv (fun v : ℝ => v/8) x = 1/8 at d
    rw [d, show 4*(x/8)+x*(1/8) = (5/8)*x by ring, abs_mul]
    norm_num
    linarith

/-- The active central flow in the scalar valley and its positive multiplier. -/
theorem central_data (t : ℝ) :
    (2+(0:ℝ))=2 ∧ deriv (fun y : ℝ => 2+y) 0 = 1 ∧
    deriv (fun y : ℝ => -y) 0 = -1 ∧ (0:ℝ)<2 ∧
    HasDerivAt (fun _ : ℝ => (0:ℝ))
      (-(deriv (fun y : ℝ => -y) 0 + deriv (fun y : ℝ => 2+y) 0 * 2/2)) t := by
  have s' := ((hasDerivAt_id (0:ℝ)).const_add 2).deriv
  have h' := (hasDerivAt_id (0:ℝ)).neg.deriv
  change deriv (fun y : ℝ => 2+y) 0 = 1 at s'
  change deriv (fun y : ℝ => -y) 0 = -1 at h'
  rw [s', h']
  norm_num
  exact hasDerivAt_const t 0

theorem coercive {D : Coeff} {ε x y : ℝ} (he : 0 < ε) (hx : x ≠ 0) (hs : |x| ≤ 1/4) :
    1+y^2/ε+q ε x ≤ 8*en D.a ε x y := by
  let Q := q ε x
  have hp : 0 < Q := div_pos (sq_pos_of_ne_zero hx) he
  have logQ : Real.log Q ≤ Q/8+2 := by
    have split : Q = Q/8*(2:ℝ)^3 := by ring
    conv_lhs => rw [split, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    have := Real.log_le_sub_one_of_pos (show 0<Q/8 by positivity)
    norm_num at *
    linarith
  have f : |Q-2| ≤ Q+2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have cr : |D.a/2*(Q-2)*x| ≤ (Q+2)/8 := calc
    _ = |D.a| * |x| * |Q-2| / 2 := by simp only [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; ring
    _ ≤ 1*(1/4)*(Q+2)/2 := by
      gcongr
      exact D.cubic
    _ = _ := by ring
  change 1+y^2/ε+Q ≤ 8*(10+y^2/ε+Q/2-Real.log Q+D.a/2*(Q-2)*x)
  linarith [(abs_le.mp cr).1, div_nonneg (sq_nonneg y) he.le]

private theorem log_error {m : ℝ} (hm : |m| ≤ 1/4) :
    m-Real.log (1+m) ≤ 2*m^2 := by
  obtain ⟨hl,hh⟩ := abs_le.mp hm
  have hp : 0<1+m := by linarith
  have hrec := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hrec
  have hmul := mul_le_mul_of_nonneg_right hrec hp.le
  have hcan : (1+m)⁻¹*(1+m)=1 := inv_mul_cancel₀ hp.ne'
  have hres : (m-Real.log (1+m))*(1+m) ≤ m^2 := by nlinarith only [hmul,hcan]
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith only [hres,mul_nonneg (sq_nonneg m) (show 0≤1+2*m by linarith)]

/-- Local estimates concern one actual GD step. The energy level is unrestricted. -/
private theorem local_data {D : Coeff} {ε x y : ℝ} (he : 0 < ε) (hx : x ≠ 0)
    (hs : |x| ≤ 1/16) (hy : |y| ≤ 1/16) :
    let p := step D ε (x,y)
    p.1 ≠ 0 ∧ |p.1| ≤ 1/4 ∧
      |en D.a ε p.1 p.2 - en D.a ε x y| ≤ 64*(1+q ε x)*(ε+x^2+y^2) := by
  let Q := q ε x
  let R := x^2*(4*D.psi x + x*deriv D.psi x)
  let m := y + D.a*x + R
  let U := ε+x^2+y^2
  have hp : 0 < Q := div_pos (sq_pos_of_ne_zero hx) he
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hq : ε*Q = x^2 := by dsimp [Q,q]; field_simp
  have hq1 : 0 ≤ 1+Q := by linarith
  have hR : |R| ≤ x^2 := calc
    _ = x^2 * |4*D.psi x + x*deriv D.psi x| := by rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    _ ≤ x^2 * 1 := mul_le_mul_of_nonneg_left (D.remainder x (by linarith)) (sq_nonneg x)
    _ = _ := mul_one _
  have hx2 : x^2 ≤ |x| := by
    nlinarith only [sq_abs x, mul_nonneg (abs_nonneg x) (show 0≤1-|x| by linarith)]
  have hax : |D.a*x| ≤ |x| := by
    rw [abs_mul]
    simpa using (mul_le_mul_of_nonneg_right D.cubic (abs_nonneg x))
  have hm : |m| ≤ |y|+2*|x| := calc
    _ ≤ |y + D.a*x| + |R| := abs_add_le _ _
    _ ≤ |y|+2*|x| := by linarith [abs_add_le y (D.a*x)]
  have hms : |m| ≤ 1/4 := by linarith
  have hmf : 0 < 1+m := by linarith [(abs_le.mp hms).1]
  have hmsq : m^2 ≤ 8*U := by
    have hh := (sq_le_sq₀ (abs_nonneg m) (show 0≤|y|+2*|x| by positivity)).mpr hm
    dsimp [U]
    nlinarith only [hh,sq_abs m,sq_abs x,sq_abs y,sq_nonneg (|y|-2*|x|),sq_nonneg y,he]
  have hx' : -(1+m)*x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hmf.ne') hx
  have hxs : |-(1+m)*x| ≤ 1/4 := by
    rw [abs_mul, abs_neg, abs_of_pos hmf]
    have := mul_le_mul (show 1+m≤5/4 by linarith [(abs_le.mp hms).2]) hs
      (abs_nonneg x) (by norm_num : (0:ℝ)≤5/4)
    linarith
  rw [step_eq]
  change -(1+m)*x ≠ 0 ∧ |-(1+m)*x| ≤ 1/4 ∧ _
  refine ⟨hx',hxs,?_⟩
  have qq : q ε (-(1+m)*x) = Q*(1+m)^2 := by dsimp [q,Q]; ring
  have yy : y+ε-x^2/2 = y+ε*(1-Q/2) := by linarith only [hq]
  have logQ : Real.log (q ε (-(1+m)*x)) = Real.log Q+2*Real.log (1+m) := by
    rw [qq, Real.log_mul hp.ne' (by positivity), Real.log_pow]; norm_num
  have cancel : (Q-2)*(m-y-D.a*x) = (Q-2)*R := by dsimp [m]; ring
  have hid : en D.a ε (-(1+m)*x) (y+ε-x^2/2) - en D.a ε x y =
      (Q-2)*R + ε*(1-Q/2)^2 + (Q/2)*m^2 + 2*(m-Real.log (1+m))
        - (D.a*x*m/2)*(Q*(3+3*m+m^2)-2) := by
    unfold en
    rw [logQ, qq, yy]
    change 10+(y+ε*(1-Q/2))^2/ε+Q*(1+m)^2/2-_+_-
      (10+y^2/ε+Q/2-Real.log Q+D.a/2*(Q-2)*x) = _
    have hz : (y+ε*(1-Q/2))^2/ε =
        y^2/ε+2*y*(1-Q/2)+ε*(1-Q/2)^2 := by field_simp; ring
    rw [hz]
    linear_combination cancel
  have hxsqU : x^2 ≤ U := by dsimp [U]; linarith [sq_nonneg y]
  have hQU : U ≤ (1+Q)*U := by nlinarith only [mul_nonneg hp.le hU]
  have h12 : |Q-2| ≤ 2*(1+Q) := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : (Q-2)*R ≤ 2*((1+Q)*U) := calc
    _ ≤ |(Q-2)*R| := le_abs_self _
    _ = |Q-2| * |R| := abs_mul _ _
    _ ≤ (2*(1+Q))*U := mul_le_mul h12 (hR.trans hxsqU) (abs_nonneg _) (by linarith)
    _ = _ := by ring
  have heQ : ε*(1+Q) ≤ U := by dsimp [U]; linarith only [hq,sq_nonneg y]
  have he1 : |1-Q/2| ≤ 1+Q := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : ε*(1-Q/2)^2 ≤ (1+Q)*U := calc
    _ ≤ ε*(1+Q)^2 := by
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp he1).1 (abs_le.mp he1).2) he.le
    _ = (1+Q)*(ε*(1+Q)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left heQ hq1
  have h3 : Q/2*m^2 ≤ 4*((1+Q)*U) := calc
    _ ≤ (1+Q)/2 * (8*U) := mul_le_mul (by linarith) hmsq (sq_nonneg _) (by linarith)
    _ = _ := by ring
  have h4 : 2*(m-Real.log (1+m)) ≤ 32*((1+Q)*U) := by linarith [log_error hms]
  have hfac : |3+3*m+m^2| ≤ 4 := by
    have small := sq_le_sq' (abs_le.mp hms).1 (abs_le.mp hms).2
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hms).1,sq_nonneg m],by linarith [(abs_le.mp hms).2]⟩
  have hfac' : |Q*(3+3*m+m^2)-2| ≤ 4*(1+Q) := calc
    _ ≤ |Q*(3+3*m+m^2)|+|2| := abs_sub _ _
    _ ≤ Q*4+2 := by rw [abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2)]; gcongr
    _ ≤ _ := by linarith
  have hxm : |x| * |m| ≤ 9*U/2 := by
    nlinarith only [sq_nonneg (|x|-|m|),sq_abs x,sq_abs m,hxsqU,hmsq]
  have hc : |D.a*x*m/2| ≤ 9*U/4 := calc
    _ = |D.a*x| * |m| / 2 := by simp [abs_div,abs_mul]
    _ ≤ |x| * |m| / 2 := by gcongr
    _ ≤ _ := by linarith
  have h5 : -((D.a*x*m/2)*(Q*(3+3*m+m^2)-2)) ≤ 9*((1+Q)*U) := calc
    _ ≤ |(D.a*x*m/2)*(Q*(3+3*m+m^2)-2)| := neg_le_abs _
    _ = _ := abs_mul _ _
    _ ≤ (9*U/4)*(4*(1+Q)) := mul_le_mul hc hfac' (abs_nonneg _) (by positivity)
    _ = _ := by ring
  have low1 : -((Q-2)*R) ≤ 2*((1+Q)*U) := calc
    _ ≤ |(Q-2)*R| := neg_le_abs _
    _ = |Q-2| * |R| := abs_mul _ _
    _ ≤ (2*(1+Q))*U := mul_le_mul h12 (hR.trans hxsqU) (abs_nonneg _) (by linarith)
    _ = _ := by ring
  have low5 : (D.a*x*m/2)*(Q*(3+3*m+m^2)-2) ≤ 9*((1+Q)*U) := calc
    _ ≤ |(D.a*x*m/2)*(Q*(3+3*m+m^2)-2)| := le_abs_self _
    _ = _ := abs_mul _ _
    _ ≤ (9*U/4)*(4*(1+Q)) := mul_le_mul hc hfac' (abs_nonneg _) (by positivity)
    _ = _ := by ring
  have low4 := Real.log_le_sub_one_of_pos hmf
  change |en D.a ε (-(1+m)*x) (y+ε-x^2/2)-en D.a ε x y| ≤ 64*(1+Q)*U
  refine abs_le.mpr ⟨?_,?_⟩
  · nlinarith only [hid,low1,low5,low4,mul_nonneg hq1 hU,
      mul_nonneg he.le (sq_nonneg (1-Q/2)),mul_nonneg hp.le (sq_nonneg m)]
  · nlinarith only [hid,h1,h2,h3,h4,h5,mul_nonneg hq1 hU]

theorem local_abs_step {D : Coeff} {ε x y : ℝ} (he : 0<ε) (hx : x≠0)
    (hs : |x|≤1/16) (hy : |y|≤1/16) :
    let p := step D ε (x,y)
    |en D.a ε p.1 p.2 - en D.a ε x y| ≤ 64*(1+q ε x)*(ε+x^2+y^2) :=
  (local_data he hx hs hy).2.2

theorem local_step {D : Coeff} {ε x y : ℝ} (he : 0 < ε) (hx : x ≠ 0)
    (hs : |x| ≤ 1/16) (hy : |y| ≤ 1/16) :
    let p := step D ε (x,y)
    p.1 ≠ 0 ∧ |p.1| ≤ 1/4 ∧
      en D.a ε p.1 p.2 ≤ en D.a ε x y*(1+512*ε*(1+q ε x)) := by
  obtain ⟨hn,hb,hd⟩ := local_data (D := D) he hx hs hy
  refine ⟨hn,hb,?_⟩
  let Q := q ε x
  let U := ε+x^2+y^2
  have hq1 : 0 ≤ 1+Q := by dsimp [Q,q]; positivity
  have hq : ε*Q = x^2 := by dsimp [Q,q]; field_simp
  have hc0 := coercive (D := D) (y := y) he hx (show |x|≤1/4 by linarith)
  have henergy : U ≤ 8*ε*en D.a ε x y := by
    have hmul := mul_le_mul_of_nonneg_left hc0 he.le
    have hycancel : ε*(y^2/ε) = y^2 := by field_simp
    dsimp [U]
    change ε*(1+y^2/ε+Q) ≤ _ at hmul
    nlinarith only [hmul,hq,hycancel]
  have hbound := mul_le_mul_of_nonneg_left henergy hq1
  change en D.a ε _ _ ≤ en D.a ε x y*(1+512*ε*(1+Q))
  change |en D.a ε _ _-en D.a ε x y| ≤ 64*(1+Q)*U at hd
  nlinarith only [(abs_le.mp hd).2,hbound]

#print axioms local_step
end EoS.ClassA

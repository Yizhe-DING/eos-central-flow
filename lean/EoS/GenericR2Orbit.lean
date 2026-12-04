module

public import EoS.GenericR2Statement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace EoS.TwoMode

theorem invariant_constant {a b u v w : ℝ → ℝ} (ode : Solves a b u v w) (t : ℝ) :
    invariant (a t) (b t) (u t) (v t) (w t) = invariant (a 0) (b 0) (u 0) (v 0) (w 0) := by
  let J := fun s => invariant (a s) (b s) (u s) (v s) (w s)
  have hz (s : ℝ) : HasDerivAt J 0 s := by
    obtain ⟨da,db,du,dv,dw⟩ := ode s
    have dP := (da.mul ((dv.mul da).add (dw.mul db))).sub
      (db.mul ((du.mul da).add (dv.mul db)))
    have dQ := ((((da.pow 2).add (db.pow 2)).add (du.pow 2)).add ((dv.pow 2).const_mul 2)).add (dw.pow 2)
    have p' : HasDerivAt (fun t => angular (a t) (b t) (u t) (v t) (w t))
        ((u s + w s)*angular (a s) (b s) (u s) (v s) (w s)) s := by
      convert dP using 1
      · funext r; rfl
      · simp [angular]; ring
    have q' : HasDerivAt (fun t => sizeSq (a t) (b t) (u t) (v t) (w t))
        (4*(u s+w s)) s := by
      convert dQ using 1
      · funext r; simp [sizeSq]
      · norm_num; ring
    convert p'.mul ((q'.neg.div_const 4).exp) using 1
    · funext r; rfl
    · simp; ring
  exact is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt) (fun s => (hz s).deriv) t 0

private theorem abs_coord {x S : ℝ} (hx : x^2 ≤ S) : |x| ≤ 1+S :=
  abs_le.mpr ⟨by nlinarith only [sq_nonneg (x+1/2),hx], by nlinarith only [sq_nonneg (x-1/2),hx]⟩

private theorem coercive_invariant (a b u v w : ℝ) :
    |invariant a b u v w| * (1+sizeSq a b u v w) ≤ 4*16^4 := by
  let S := sizeSq a b u v w
  let K := 1+S
  have ha : a^2 ≤ S := by dsimp [S,sizeSq]; nlinarith only [sq_nonneg b,sq_nonneg u,sq_nonneg v,sq_nonneg w]
  have hb : b^2 ≤ S := by dsimp [S,sizeSq]; nlinarith only [sq_nonneg a,sq_nonneg u,sq_nonneg v,sq_nonneg w]
  have hu : u^2 ≤ S := by dsimp [S,sizeSq]; nlinarith only [sq_nonneg a,sq_nonneg b,sq_nonneg v,sq_nonneg w]
  have hv : v^2 ≤ S := by dsimp [S,sizeSq]; nlinarith only [sq_nonneg a,sq_nonneg b,sq_nonneg u,sq_nonneg v,sq_nonneg w]
  have hw : w^2 ≤ S := by dsimp [S,sizeSq]; nlinarith only [sq_nonneg a,sq_nonneg b,sq_nonneg u,sq_nonneg v]
  have hs : 0 ≤ S := (sq_nonneg a).trans ha
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have prod {x y : ℝ} (hx : x^2 ≤ S) (hy : y^2 ≤ S) : |x*y| ≤ K*K := by
    rw [abs_mul]; exact mul_le_mul (abs_coord hx) (abs_coord hy) (abs_nonneg _) hK
  have pair {x y z p : ℝ} (hx : x^2 ≤ S) (hy : y^2 ≤ S) (hz : z^2 ≤ S) (hp : p^2 ≤ S) :
      |x*y+z*p| ≤ 2*(K*K) := by linarith only [abs_add_le (x*y) (z*p), prod hx hy,prod hz hp]
  have hP : |angular a b u v w| ≤ 4*K^3 := by
    have h₁ := mul_le_mul (abs_coord ha) (pair hv ha hw hb) (abs_nonneg _) hK
    have h₂ := mul_le_mul (abs_coord hb) (pair hu ha hv hb) (abs_nonneg _) hK
    dsimp [angular]
    have h := abs_sub (a*(v*a+w*b)) (b*(u*a+v*b))
    rw [abs_mul a,abs_mul b] at h
    change |a| * _ ≤ K*(2*(K*K)) at h₁
    change |b| * _ ≤ K*(2*(K*K)) at h₂
    linarith only [h,h₁,h₂]
  have hKe : K ≤ 16*Real.exp (S/16) := by dsimp [K]; linarith only [Real.add_one_le_exp (S/16)]
  have he4 := pow_le_pow_left₀ hK hKe 4
  have hid : Real.exp (S/16)^4 = Real.exp (S/4) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [mul_pow,hid] at he4
  have hp4 := mul_le_mul_of_nonneg_right hP hK
  have hresult : |angular a b u v w| *K ≤ (4*16^4)*Real.exp (S/4) := by nlinarith only [hp4,he4]
  change |angular a b u v w * Real.exp (-S/4)| * K ≤ _
  rw [abs_mul,abs_of_pos (Real.exp_pos _),neg_div,Real.exp_neg]
  calc
    _ = (|angular a b u v w| *K)/Real.exp (S/4) := by ring
    _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).mpr hresult

private theorem primitive_mean {f g : ℝ → ℝ} {c B T : ℝ} (hg : Continuous g)
    (df : ∀ t, HasDerivAt f (c-g t) t) (ht : 0 < T)
    (hf0 : |f 0| ≤ B) (hfT : |f T| ≤ B) :
    |(∫ t in (0:ℝ)..T, g t)/T-c| ≤ 2*B/T := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=T) (fun t _ => df t) ((continuous_const.sub hg).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), intervalIntegral.integral_const] at hi
  simp only [sub_zero, smul_eq_mul] at hi
  have hid : (∫ t in (0:ℝ)..T, g t)/T-c = (f 0-f T)/T := by field_simp; linarith
  rw [hid,abs_div,abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  linarith only [abs_sub (f 0) (f T), hf0, hfT]

theorem generic_orbit : GenericOrbitStatement := by
  intro a b u v w ode hangular
  refine ⟨invariant_constant ode, ?_⟩
  let J := |invariant (a 0) (b 0) (u 0) (v 0) (w 0)|
  have hJ : 0 < J := abs_pos.mpr (mul_ne_zero hangular (Real.exp_pos _).ne')
  let B := (4*16^4)/J
  have bounds (t : ℝ) : sizeSq (a t) (b t) (u t) (v t) (w t) ≤ B := by
    have h := coercive_invariant (a t) (b t) (u t) (v t) (w t)
    rw [invariant_constant ode t] at h
    change J*(1+_) ≤ _ at h
    apply (le_div_iff₀ hJ).mpr
    linarith only [h,hJ]
  refine ⟨B, by dsimp [B]; positivity, bounds, ?_⟩
  intro T ht
  have coord {c : ℝ} (hc : c^2 ≤ B) : |c| ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hc
  have bu (t : ℝ) : |u t| ≤ Real.sqrt B := by
    apply coord; have h := bounds t; unfold sizeSq at h
    linarith only [h,sq_nonneg (a t),sq_nonneg (b t),sq_nonneg (v t),sq_nonneg (w t)]
  have bv (t : ℝ) : |v t| ≤ Real.sqrt B := by
    apply coord; have h := bounds t; unfold sizeSq at h
    linarith only [h,sq_nonneg (a t),sq_nonneg (b t),sq_nonneg (u t),sq_nonneg (w t),sq_nonneg (v t)]
  have bw (t : ℝ) : |w t| ≤ Real.sqrt B := by
    apply coord; have h := bounds t; unfold sizeSq at h
    linarith only [h,sq_nonneg (a t),sq_nonneg (b t),sq_nonneg (v t),sq_nonneg (u t)]
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun t => (ode t).1.continuousAt
  have cb : Continuous b := continuous_iff_continuousAt.mpr fun t => (ode t).2.1.continuousAt
  refine ⟨primitive_mean (ca.pow 2) (fun t => (ode t).2.2.1) ht (bu 0) (bu T), ?_,
    primitive_mean (cb.pow 2) (fun t => (ode t).2.2.2.2) ht (bw 0) (bw T)⟩
  simpa using primitive_mean (c:=0) (ca.mul cb)
    (fun t => by simpa using (ode t).2.2.2.1) ht (bv 0) (bv T)

end EoS.TwoMode

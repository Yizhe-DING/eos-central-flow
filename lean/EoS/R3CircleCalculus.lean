module

public import EoS.R3Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open Set Filter Topology MeasureTheory
open scoped ContDiff Interval

def radialAction (m : ℝ → ℝ) := circleMean (fun p => p.2.2^2*m p.2.1)
def radialPeriod (m : ℝ → ℝ) := circleMean (fun p => m p.2.1)

theorem radialAction_smooth {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (radialAction m) :=
  circleMean_smooth (by fun_prop)

theorem radialPeriod_smooth {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (radialPeriod m) :=
  circleMean_smooth (by fun_prop)

private def Q (p : CircleState) (t : ℝ) := (rotate t p).2.1
private def Y (p : CircleState) (t : ℝ) := (rotate t p).2.2

private theorem angularQ (p : CircleState) (t : ℝ) : HasDerivAt (Q p) (Y p t) t := by
  convert (((Real.hasDerivAt_cos t).const_mul p.2.1).add
    ((Real.hasDerivAt_sin t).const_mul p.2.2)) using 1
  all_goals first | rfl | (dsimp only [Y,rotate]; ring)

private theorem angularY (p : CircleState) (t : ℝ) : HasDerivAt (Y p) (-Q p t) t := by
  convert (((Real.hasDerivAt_sin t).const_mul (-p.2.1)).add
    ((Real.hasDerivAt_cos t).const_mul p.2.2)) using 1
  all_goals first | rfl | (dsimp only [Q,rotate]; ring)

private theorem dot_rotate (p v : CircleState) (t : ℝ) :
    Q p t*Q v t + Y p t*Y v t = p.2.1*v.2.1+p.2.2*v.2.2 := by
  dsimp [Q,Y,rotate]
  linear_combination (p.2.1*v.2.1+p.2.2*v.2.2) * Real.sin_sq_add_cos_sq t

private theorem param_derivative (G : ℝ → ℝ → ℝ) (D : ℝ → ℝ) {a b : ℝ}
    (hG : ContDiff ℝ 1 G.uncurry) (hD : Continuous D)
    (h : ∀ t, HasDerivAt (fun s => G s t) (D t) 0) :
    HasDerivAt (fun s => ∫ t in a..b, G s t) (∫ t in a..b, D t) 0 := by
  have hd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (f:=G) (a:=a) (b:=b)
    (x₀:=0) (μ:=volume) (u:=univ) univ_mem hG.contDiffOn).hasDerivAt
  have eq (t : ℝ) : fderiv ℝ (fun s => G s t) 0 =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (D t)) := (h t).hasFDerivAt.fderiv
  simp_rw [eq] at hd
  rw [ContinuousLinearMap.intervalIntegral_apply] at hd
  · simpa using hd
  · exact ((StrongDual.smulRightL ℝ ℝ ℝ 1).continuous.comp hD).intervalIntegrable _ _

theorem radial_fderiv {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) (p v : CircleState) :
    fderiv ℝ (radialAction m) p v =
      radialPeriod m p*(p.2.1*v.2.1+p.2.2*v.2.2) := by
  let T := 2*Real.pi
  let line (s : ℝ) := p+s • v
  let dot := p.2.1*v.2.1+p.2.2*v.2.2
  let G (s t : ℝ) := (Y p t+s*Y v t)^2*m (Q p t+s*Q v t)
  let D (t : ℝ) := 2*Y p t*Y v t*m (Q p t)+(Y p t)^2*deriv m (Q p t)*Q v t
  let U (t : ℝ) := Y p t*m (Q p t)*Q v t
  have hD : Continuous D := by
    have := hm.continuous_deriv (by simp)
    dsimp [D,Y,Q,rotate]; fun_prop
  have hG : ContDiff ℝ 1 G.uncurry := by
    have hm1 := hm.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)
    dsimp [Function.uncurry,G,Y,Q,rotate]; fun_prop
  have dm (x : ℝ) := ((hm.differentiable (by simp)) x).hasDerivAt
  have hder (t : ℝ) : HasDerivAt (fun s => G s t) (D t) 0 := by
    have y := ((hasDerivAt_id (0:ℝ)).mul_const (Y v t)).const_add (Y p t)
    have q := ((hasDerivAt_id (0:ℝ)).mul_const (Q v t)).const_add (Q p t)
    convert ((y.pow 2).mul ((dm _).comp 0 q)) using 1
    all_goals first | rfl | (simp [D]; ring)
  have hU (t : ℝ) : HasDerivAt U (D t-dot*m (Q p t)) t := by
    have h := (((angularY p t).mul ((dm _).comp t (angularQ p t))).mul (angularQ v t))
    convert h using 1
    · rfl
    dsimp only [D,dot,Pi.mul_apply,Function.comp_apply]
    linear_combination m (Q p t) * dot_rotate p v t
  have shift : (∫ t in (0:ℝ)..T, D t) = (∫ t in (0:ℝ)..T, m (Q p t))*dot := by
    have hc : Continuous (fun t => dot*m (Q p t)) := by dsimp [Q,rotate]; fun_prop
    have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T)
      (fun t _ => hU t) ((hD.sub hc).intervalIntegrable _ _)
    change (∫ t in (0:ℝ)..T, D t-dot*m (Q p t)) = U T-U 0 at hz
    rw [intervalIntegral.integral_sub (f:=D) (g:=fun t => dot*m (Q p t)) (hD.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at hz
    simp [U,Y,Q,T,rotate] at hz
    change (∫ t in (0:ℝ)..2*Real.pi, D t) = (∫ t in (0:ℝ)..2*Real.pi, m (Q p t))*dot
    simp only [Q,rotate]
    linarith
  have param := (param_derivative G D (a:=0) (b:=T) hG hD hder).div_const T
  have mean_eq (s : ℝ) : radialAction m (line s) = (∫ t in (0:ℝ)..T, G s t)/T := by
    unfold radialAction circleMean
    apply congrArg (· /T); apply intervalIntegral.integral_congr
    intro t _
    have q : Q (line s) t=Q p t+s*Q v t := by dsimp [Q,line,rotate]; ring
    have y : Y (line s) t=Y p t+s*Y v t := by dsimp [Y,line,rotate]; ring
    change Y (line s) t^2*m (Q (line s) t) = _
    rw [q,y]
  have line_der : HasDerivAt line v 0 := by
    convert (((hasDerivAt_id (0:ℝ)).smul_const v).const_add p) using 1 <;> simp [line]
  have hlin := ((radialAction_smooth hm).differentiable (by simp) (line 0)).hasFDerivAt.comp_hasDerivAt 0 line_der
  change HasDerivAt (fun s => radialAction m (line s)) _ 0 at hlin
  simp_rw [mean_eq] at hlin
  have result := hlin.unique param
  rw [shift] at result
  simp only [line,zero_smul,add_zero] at result
  change _ = (∫ t in (0:ℝ)..T, m (Q p t))/T*dot
  rw [result]; ring


def angularVector (p : CircleState) : CircleState := (0,p.2.2,-p.2.1)

theorem angular_rotate (p : CircleState) :
    HasDerivAt (fun s => rotate s p) (angularVector p) 0 := by
  have hh := (HasDerivAt.prodMk (hasDerivAt_const (0:ℝ) p.1) ((angularQ p 0).prodMk (angularY p 0)))
  simpa [Q,Y,rotate,angularVector] using hh

theorem period_angular {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) (p : CircleState) :
    fderiv ℝ (radialPeriod m) p (angularVector p) = 0 := by
  have h := ((radialPeriod_smooth hm).differentiable (by simp) (rotate 0 p)).hasFDerivAt.comp_hasDerivAt 0 (angular_rotate p)
  change HasDerivAt (fun s => circleMean (fun z => m z.2.1) (rotate s p)) _ 0 at h
  simp_rw [circleMean_rotate] at h
  have he := h.unique (hasDerivAt_const 0 _)
  simpa [rotate] using he

def circleSource (m : ℝ → ℝ) (p : CircleState) :=
  (radialPeriod m p * (p.2.2^2*m p.2.1+p.2.1) - radialAction m p*m p.2.1)/(2*p.1)

theorem source_smooth {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) :
    ContDiffOn ℝ ∞ (circleSource m) positiveCylinder := by
  have hj := radialAction_smooth hm
  have hh := radialPeriod_smooth hm
  unfold circleSource
  fun_prop (disch := intros p hp; change 0<p.1 at hp; positivity)

private theorem add_mean (f g : CircleState → ℝ) (hf : Continuous f) (hg : Continuous g) (p : CircleState) :
    circleMean (fun z => f z+g z) p = circleMean f p + circleMean g p := by
  have rot : Continuous (fun t => rotate t p) := by unfold rotate; fun_prop
  unfold circleMean; rw [intervalIntegral.integral_add (f:=fun t => f (rotate t p)) (g:=fun t => g (rotate t p)) ((hf.comp rot).intervalIntegrable _ _)
    ((hg.comp rot).intervalIntegrable _ _)]; ring

private theorem sub_mean (f g : CircleState → ℝ) (hf : Continuous f) (hg : Continuous g) (p : CircleState) :
    circleMean (fun z => f z-g z) p = circleMean f p - circleMean g p := by
  have rot : Continuous (fun t => rotate t p) := by unfold rotate; fun_prop
  unfold circleMean; rw [intervalIntegral.integral_sub (f:=fun t => f (rotate t p)) (g:=fun t => g (rotate t p)) ((hf.comp rot).intervalIntegrable _ _)
    ((hg.comp rot).intervalIntegrable _ _)]; ring

private theorem mult_mean (c : ℝ) (f : CircleState → ℝ) (p : CircleState) :
    circleMean (fun z => c*f z) p = c*circleMean f p := by
  unfold circleMean; rw [intervalIntegral.integral_const_mul]; ring

private theorem first_mean (p : CircleState) : circleMean (fun z => z.2.1) p = 0 := by
  unfold circleMean; dsimp only [rotate]
  rw [intervalIntegral.integral_add (f:=fun t => p.2.1*Real.cos t) (g:=fun t => p.2.2*Real.sin t)
    ((continuous_const.mul Real.continuous_cos).intervalIntegrable _ _)
    ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _)]
  simp

theorem source_mean_zero {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) (p : CircleState) :
    circleMean (circleSource m) p = 0 := by
  let f (z : CircleState) := z.2.2^2*m z.2.1
  let q (z : CircleState) := z.2.1
  let g (z : CircleState) := m z.2.1
  let M := radialPeriod m p
  let J := radialAction m p
  let G (z : CircleState) := (2*p.1)⁻¹*(M*(f z+q z)-J*g z)
  have he : circleMean (circleSource m) p = circleMean G p := by
    unfold circleMean
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [circleSource,radialPeriod,radialAction]
    rw [circleMean_rotate,circleMean_rotate]
    dsimp [G,M,J,radialPeriod,radialAction,f,g,q]
    rw [show (rotate t p).1=p.1 by rfl]
    ring
  rw [he,mult_mean,sub_mean,mult_mean,mult_mean,add_mean,first_mean]
  · change (2*p.1)⁻¹*(M*(J+0)-J*M)=0
    ring
  all_goals dsimp [f,g,q]; fun_prop

end EoS.R3.Action

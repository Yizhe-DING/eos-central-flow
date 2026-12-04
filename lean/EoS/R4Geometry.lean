module

public import EoS.R4GeometryStatement

@[expose] public section
noncomputable section
namespace EoS.R4
open Set MeasureTheory
open scoped BigOperators ContDiff

theorem disk_mean : DiskMeanStatement := by
  intro b d H lo hi _ hd hlo hhi
  let f (l : ℝ) := 2*(H-R3.Action.V b d l)
  have df (l : ℝ) : HasDerivAt f (2*b-d*Real.exp (2*l)) l := by
    unfold f R3.Action.V
    have de := (((hasDerivAt_id l).const_mul 2).exp.const_mul d).div_const 4
    have dv := ((hasDerivAt_id l).const_mul (-b)).add de
    convert (dv.const_sub H).const_mul 2 using 1
    · rfl
    · simp only [id_eq]; ring
  have v := intervalIntegral.integral_comp_mul_deriv (a:=lo) (b:=hi) (g:=Real.sqrt)
    (fun x _ => df x) (by fun_prop) Real.continuous_sqrt
  have e : f lo = f hi := by simp [f,hlo,hhi]
  rw [e, intervalIntegral.integral_same] at v
  have hw : Continuous (width b d H) := by unfold width R3.Action.V; fun_prop
  have he : Continuous (fun l : ℝ => Real.exp (2*l)*width b d H l) := by fun_prop
  have eqn (l : ℝ) : ((Real.sqrt ∘ f) l)*(2*b-d*Real.exp (2*l)) =
      (b*width b d H l) - (d/2)*(Real.exp (2*l)*width b d H l) := by
    dsimp [width, f]; ring
  simp_rw [eqn] at v
  rw [intervalIntegral.integral_sub (f:=fun l => b*width b d H l)
      (g:=fun l => (d/2)*(Real.exp (2*l)*width b d H l)) ((continuous_const.mul hw).intervalIntegrable _ _)
      ((continuous_const.mul he).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at v
  field_simp
  linarith only [v]

private theorem partial_smooth {m : ℕ} {f : Frame m → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Option (Fin m)) : ContDiff ℝ ∞ (partialD f i) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem tangent_div : TangentDivStatement := by
  intro m s h w p hs hh hw hn
  have localTerm (j : Fin m) :
      partialD (fun y => -partialD h (some j) y - w y/2*partialD s (some j) y)
        (some j) p =
      -partialD (partialD h (some j)) (some j) p -
        w p/2*partialD (partialD s (some j)) (some j) p := by
    have H := ((partial_smooth hh (some j)).differentiable (by simp) p).hasFDerivAt
    have S := ((partial_smooth hs (some j)).differentiable (by simp) p).hasFDerivAt
    have W : DifferentiableAt ℝ (fun y => w y / 2) p := by fun_prop
    have diff := (H.neg.sub (W.hasFDerivAt.mul S)).fderiv
    change (fderiv ℝ (-partialD h (some j) - (fun y => w y/2) * partialD s (some j)) p) _ = _
    rw [diff, hn j, zero_smul,add_zero]
    rfl
  simp_rw [localTerm]
  simp [lap, Fintype.sum_option, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem flip_cubic : FlipStatement := by
  intro φ ψ
  let a := -3*φ
  let b := -4*ψ
  let m (x : ℝ) := a+b*x
  let v (x : ℝ) := -1+x*m x
  refine ⟨fun x => a*(-2*b+(m x)^2)+b*m x*((v x)^2-v x+1),by dsimp [m,v]; fun_prop,?_⟩
  intro x
  dsimp [flip,a,b,m,v]; ring

end EoS.R4

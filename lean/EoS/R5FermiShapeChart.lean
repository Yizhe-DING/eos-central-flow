module

public import EoS.R5FermiShapeStatement
import Mathlib.Analysis.Calculus.Taylor

/- A C² change of the base chart cannot eliminate the cubic shape error at
   the sphere's north pole. The radial seed here is the full-tube test. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiShape
open Set Filter
open scoped Topology ContDiff

private theorem taylor_ray {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (df : deriv f 0 = 1) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ x ∈ Icc 0 r, |f x-f 0-x| ≤ K*x^2 := by
  obtain ⟨U,hU,reg⟩ := hf.contDiffOn (m:=2) le_rfl (by simp)
  obtain ⟨d,hd,ball⟩ := Metric.mem_nhds_iff.mp hU
  let r := d/2
  have hr : 0 < r := by dsimp [r]; linarith
  have incl : Icc 0 r ⊆ U := by
    intro x hx
    apply ball
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
    exact hx.2.trans_lt (by dsimp [r]; linarith)
  obtain ⟨C,bound⟩ := exists_taylor_mean_remainder_bound (n:=1) (reg.mono incl)
  refine ⟨r,max 1 C,hr,lt_of_lt_of_le one_pos (le_max_left ..),?_⟩
  intro x hx
  have derivW : derivWithin f (Icc 0 r) 0 = 1 :=
    ((hf.differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc hr) 0 (left_mem_Icc.mpr hr.le))).trans df
  have approx := bound x hx
  simp only [taylorWithinEval_succ,taylor_within_zero_eval,iteratedDerivWithin_one,derivW,
    Nat.factorial_zero,Nat.cast_one,zero_add,mul_one,
    sub_zero,pow_one,smul_eq_mul,Real.norm_eq_abs] at approx
  calc
    _ = |f x-(f 0+x)| := by congr 1; ring
    _ ≤ C*x^2 := by simpa using approx
    _ ≤ max 1 C*x^2 := mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)

/-- Every normalized C² scalar observable on the ray preserves the obstruction
   to an O((ε+‖ξ‖²)²) tangent error for ε=t² and the radial seed ξ=t. -/
theorem reparameterized_shape {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (df : deriv f 0=1)
    {C μ : ℝ} (hC : 0<C) (hμ : 0<μ) :
    ∃ t : ℝ, 0<t ∧ t<μ ∧
      C*(t^2+t^2)^2 < |f (t^2/Real.sqrt (1+5*t^4/4))-f 0-t^2*(1+t)| := by
  obtain ⟨r,K,hr,hK,law⟩ := taylor_ray hf df
  obtain ⟨t,ht,small⟩ := exists_between (lt_min (lt_min hμ hr)
    (lt_min one_pos (show 0<1/(K+4*C) by positivity)))
  obtain ⟨⟨htμ,htr⟩,ht1,htC⟩ := (lt_min_iff.mp small).imp lt_min_iff.mp lt_min_iff.mp
  have budget := (lt_div_iff₀ (show 0<K+4*C by positivity)).mp htC
  have d2 : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1.le)]
  let a := t^2/Real.sqrt (1+5*t^4/4)
  have den : 1 ≤ Real.sqrt (1+5*t^4/4) := Real.one_le_sqrt.mpr (by nlinarith [pow_nonneg ht.le 4])
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have cap : a ≤ t^2 := div_le_self (sq_nonneg t) den
  have remainder := (abs_le.mp (law a ⟨ha,cap.trans (d2.trans htr.le)⟩)).2
  have asq : K*a^2 ≤ K*(t^2)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha cap 2) hK.le
  refine ⟨t,ht,htμ,?_⟩
  apply lt_of_lt_of_le _ (neg_le_abs _)
  change C*(t^2+t^2)^2 < -(f a-f 0-t^2*(1+t))
  nlinarith only [remainder,cap,asq,mul_lt_mul_of_pos_right budget (pow_pos ht 3)]

/-- For a smooth base chart with invertible derivative L, pulling back its
   output by L⁻¹ and testing the second component gives a normalized observable
   along (a/2,a). No identity first-derivative assumption on the chart is needed. -/
theorem chart_shape (chart : ℝ × ℝ → ℝ × ℝ) (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (smooth : ContDiffAt ℝ 2 chart 0) (der : HasFDerivAt chart L.toContinuousLinearMap 0)
    {C μ : ℝ} (hC : 0<C) (hμ : 0<μ) :
    let f := fun a : ℝ => (L.symm (chart (a/2,a))).2
    ∃ t : ℝ, 0<t ∧ t<μ ∧
      C*(t^2+t^2)^2 < |f (t^2/Real.sqrt (1+5*t^4/4))-f 0-t^2*(1+t)| := by
  let ray := fun a : ℝ => (a/2,a)
  have origin : ray 0=0 := by simp [ray]
  have raySmooth : ContDiff ℝ 2 ray := by dsimp [ray]; fun_prop
  have rayDer : HasDerivAt ray ((1:ℝ)/2,1) 0 :=
    ((hasDerivAt_id (0:ℝ)).div_const 2).prodMk (hasDerivAt_id (0:ℝ))
  apply reparameterized_shape (f:=fun a : ℝ => (L.symm (chart (ray a))).2) _ _ hC hμ
  · exact (L.symm.contDiff.contDiffAt.comp 0
      ((origin ▸ smooth : ContDiffAt ℝ 2 chart (ray 0)).comp 0 raySmooth.contDiffAt)).snd
  · have d := (origin ▸ der : HasFDerivAt chart L.toContinuousLinearMap (ray 0)).comp_hasDerivAt
      (f:=ray) 0 rayDer
    have inv := L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d
    have second := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 inv
    simpa [Function.comp_def] using second.deriv

#print axioms chart_shape
end EoS.R5.FermiShape

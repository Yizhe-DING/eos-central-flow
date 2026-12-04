module

public import EoS.R5FermiShapeStatement

/- Target: derive the radial-fiber obstruction from Cartesian GD, including
   every differentiable normal gauge. The stable test is a full-tube test.
   We pull back the scalar loss before taking its coordinate derivative. -/
public section
noncomputable section
namespace EoS.R5.FermiShape

open Filter
open scoped Topology

private theorem tube (ε u v w x : ℝ) (hd : u^2+v^2 < 1) (hw : 0 < 1+w) :
    radius (fermi u v w x) = 1+w ∧ readV (fermi u v w x) = v ∧
    loss ε (fermi u v w x) = fiberLoss ε u v w x := by
  have hh : 0 ≤ 1-u^2-v^2 := by linarith
  have rs : ((1+w)*u)^2+((1+w)*v)^2+((1+w)*Real.sqrt (1-u^2-v^2))^2 = (1+w)^2 := by
    linear_combination (1+w)^2 * Real.sq_sqrt hh
  have hr : radius (fermi u v w x) = 1+w := by
    change Real.sqrt _ = _
    rw [show (fermi u v w x).1.1^2 + (fermi u v w x).1.2^2 + (fermi u v w x).2.1^2 =
        (1+w)^2 from rs, Real.sqrt_sq hw.le]
  refine ⟨hr,?_,?_⟩
  · rw [readV,hr]; change (1+w)*v/(1+w) = v; field_simp
  · rw [loss,hr]; unfold fermi fiberLoss; dsimp
    field_simp
    ring

private theorem radial_derivative (k : ℝ) (hk : 0 < k) :
    HasDerivAt (fun v : ℝ => Real.sqrt (v^2+k^2)) 0 0 := by
  have h : HasDerivAt (fun v : ℝ => v^2+k^2) 0 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).pow 2).add_const (k^2)
  simpa using h.sqrt (by simp [hk.ne'])

private theorem cartesian (t : ℝ) (ht : 0<t) :
    gd (t^2) (seed t) = ((t^2/2,t^2),(1,0)) := by
  let k := 1+t
  have hk : 0<k := by dsimp [k]; linarith
  have hh := ((radial_derivative k hk).sub_const 1).pow 2
  have hq : HasDerivAt (fun v : ℝ => (Real.sqrt (v^2+k^2)-1)^2/2) 0 0 := by
    simpa using hh.div_const 2
  have hx : deriv (fun v : ℝ => loss (t^2) ((v,0),(k,0))) 0 = -t^2/2 := by
    have d := hq.add (((hasDerivAt_id (0:ℝ)).neg.div_const 2).const_mul (t^2))
    simpa [loss,radius,div_eq_mul_inv,Pi.add_def] using d.deriv
  have hy : deriv (fun v : ℝ => loss (t^2) ((0,v),(k,0))) 0 = -t^2 := by
    have d := hq.add ((hasDerivAt_id (0:ℝ)).neg.const_mul (t^2))
    simpa [loss,radius,Pi.add_def] using d.deriv
  have hz : deriv (fun v : ℝ => loss (t^2) ((0,0),(v,0))) k = t := by
    have near : (fun v : ℝ => loss (t^2) ((0,0),(v,0))) =ᶠ[𝓝 k] fun v => (v-1)^2/2 := by
      filter_upwards [lt_mem_nhds hk] with v hv
      simp [loss,radius,Real.sqrt_sq hv.le]
    have d := ((((hasDerivAt_id k).sub_const 1).pow 2).div_const 2).congr_of_eventuallyEq near
    convert d.deriv using 1
    dsimp [k]
    ring
  have hw : deriv (fun v : ℝ => loss (t^2) ((0,0),(k,v))) 0 = 0 := by
    simp (disch := fun_prop) [loss,radius,deriv_fun_add]
  have se : seed t = ((0,0),(k,0)) := by simp [seed,fermi,k]
  rw [se,gd]
  change ((0-deriv _ 0,0-deriv _ 0),(k-deriv _ k,0-deriv _ 0)) = _
  rw [hx,hy,hz,hw]
  dsimp [k]
  congr 2 <;> ring

private theorem true_step (t : ℝ) (ht : 0<t) :
    gd (t^2) (seed t) = ((t^2/2,t^2),(1,0)) ∧
    readV (gd (t^2) (seed t)) = t^2/Real.sqrt (1+5*t^4/4) := by
  refine ⟨cartesian t ht,?_⟩
  rw [cartesian t ht]
  unfold readV radius
  dsimp
  congr 2
  ring

private theorem prediction (t : ℝ) (ht : 0<t) {a b : ℝ → ℝ} (hg : Gauge a b) :
    eulerV t a b = t^2*(1+t) := by
  obtain ⟨da,db,a0,b0,unit⟩ := hg
  have wpos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+t*a v := by
    apply ContinuousAt.eventually_lt continuousAt_const (continuousAt_const.add (continuousAt_const.mul da.continuousAt))
    simpa [a0] using (show 0 < 1+t by linarith)
  have disc : ∀ᶠ v in 𝓝 (0:ℝ), v^2 < 1 := by
    apply ContinuousAt.eventually_lt (continuousAt_id.pow 2) continuousAt_const
    norm_num
  have near : (fun v => loss (t^2) (fermi 0 v (t*a v) (t*b v))) =ᶠ[𝓝 (0:ℝ)]
      fun v => t^2*(1+(b v)^2)/2-t^2*(1+t*a v)*v := by
    filter_upwards [wpos,disc,unit] with v hw hd hab
    rw [(tube (t^2) 0 v _ _ (by simpa using hd) hw).2.2]
    unfold fiberLoss
    linear_combination t^2/2 * hab
  have hleft := ((((db.hasDerivAt.pow 2).const_add 1).const_mul (t^2)).div_const 2)
  have hright := ((((da.hasDerivAt.const_mul t).const_add 1).const_mul (t^2)).mul (hasDerivAt_id (0:ℝ)))
  have d := (hleft.sub hright).congr_of_eventuallyEq near
  unfold eulerV
  rw [d.deriv]
  simp [a0,b0]

private theorem residual_bound (t : ℝ) (ht : 0<t) {a b : ℝ → ℝ} (hg : Gauge a b) :
    residual t a b ≤ -t^3 := by
  rw [residual,(true_step t ht).2,prediction t ht hg]
  have hs : 1 ≤ Real.sqrt (1+5*t^4/4) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg (t^2)]
  have hspos : 0 < Real.sqrt (1+5*t^4/4) := by linarith
  have hh : t^2 / Real.sqrt (1+5*t^4/4) ≤ t^2 := by
    apply (div_le_iff₀ hspos).2
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hs)]
  linarith

theorem shape : ShapeStatement := by
  refine ⟨tube,true_step,?_⟩
  intro a b hg
  refine ⟨fun t ht => ⟨prediction t ht hg,residual_bound t ht hg⟩,?_⟩
  intro C μ hC hμ
  let t := min μ (1/(4*C))/2
  have ht : 0<t := by dsimp [t]; positivity
  have hsmall : t < 1/(4*C) := by
    have h := min_le_right μ (1/(4*C)); dsimp [t] at *; linarith [ht]
  have hμt : t < μ := by
    have h := min_le_left μ (1/(4*C)); dsimp [t] at *; linarith [ht]
  have hc : t*(4*C) < 1 := (lt_div_iff₀ (by positivity : 0 < 4*C)).1 hsmall
  have hb := residual_bound t ht hg
  refine ⟨t,ht,hμt,?_⟩
  rw [abs_of_nonpos (by linarith [pow_pos ht 3] : residual t a b ≤ 0)]
  nlinarith [mul_pos (pow_pos ht 3) (sub_pos.mpr hc)]

example : type_of% shape = ShapeStatement := rfl
#print axioms shape

end EoS.R5.FermiShape

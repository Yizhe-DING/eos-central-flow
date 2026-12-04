module

public import EoS.ClassAGlobal

@[expose] public section
noncomputable section
namespace EoS.Realization
open scoped ContDiff
open Filter Topology

/-- Sharpness of the quadratic background away from the tube. -/
def background (y : ℝ) : ℝ := 2+y/(1+y^2)

private theorem bg_smooth : ContDiff ℝ ∞ background := by
  unfold background; fun_prop (disch := first | positivity | (intro x; positivity))

private theorem bg_pos (y : ℝ) : 0 < background y := by
  have hh : -(1:ℝ) ≤ y/(1+y^2) := (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (y+1),sq_nonneg y])
  unfold background; linarith

private theorem gate_smooth : ContDiff ℝ ∞ gate :=
  (@Real.smoothTransition.contDiff ⊤).comp (by fun_prop)

private theorem gnn (y : ℝ) : 0 ≤ gate y := Real.smoothTransition.nonneg _
private theorem gle (y : ℝ) : gate y ≤ 1 := Real.smoothTransition.le_one _

/-- The extension has a single regular threshold hyperplane, even outside
the region where the GD orbit is estimated. -/
def regularExtension (D : Coupled.Coeff) : Loss D where
  g x y z := (gate x*gate y)*Coupled.loss D 0 x y z +
    (1-gate x*gate y)*background y*x^2/2
  smooth := by
    have gg := gate_smooth
    have bg := bg_smooth
    have ps : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => D.psi p.1.1 p.2) :=
      D.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    unfold Coupled.loss
    fun_prop
  nonnegative x y z := by
    have c0 := mul_nonneg (gnn x) (gnn y)
    have c1 : gate x*gate y ≤ 1 := by simpa using mul_le_mul (gle x) (gle y) (gnn y) zero_le_one
    have base := mul_nonneg (mul_nonneg (sub_nonneg.mpr c1) (bg_pos y).le) (sq_nonneg x)
    by_cases h : gate x*gate y = 0
    · rw [h,zero_mul,zero_add]; rw [h] at base; linarith
    · have xx := left_ne_zero_of_mul h
      have yy := right_ne_zero_of_mul h
      exact add_nonneg (mul_nonneg c0 (local_nonnegative D z (gate_support xx) (gate_support yy)))
        (div_nonneg base (by norm_num))
  valley y z := by simp [Coupled.loss]
  localForm x y z hx hy := by simp [gate_small hx,gate_small hy]

def regularSlope (y : ℝ) : ℝ := 2 + y*(gate y+(1-gate y)/(1+y^2))

private theorem square_times_hessian (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) :
    deriv (deriv (fun x : ℝ => x^2*b x)) 0 = 2*b 0 := by
  have db := hb.differentiable (by simp)
  have db' := (hb.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).differentiable_deriv_two
  have dx (v : ℝ) : deriv (fun x : ℝ => x^2*b x) v = 2*v*b v+v^2*deriv b v := by
    have d := (((hasDerivAt_id v).pow 2).mul (db v).hasDerivAt).deriv
    change deriv (fun x : ℝ => x^2*b x) v = _ at d
    rw [d]; simp
  have d0 := ((((hasDerivAt_id (0:ℝ)).const_mul 2).mul (db 0).hasDerivAt).add
    (((hasDerivAt_id (0:ℝ)).pow 2).mul (db' 0).hasDerivAt)).deriv
  rw [funext dx]
  change deriv (fun x : ℝ => 2*x*b x+x^2*deriv b x) 0 = _
  change deriv (fun x : ℝ => 2*x*b x+x^2*deriv b x) 0 = _ at d0
  simpa using d0

theorem regular_hessian (D : Coupled.Coeff) (y z : ℝ) :
    deriv (deriv (fun x => (regularExtension D).g x y z)) 0 = regularSlope y := by
  let b (x : ℝ) := gate x*gate y*((2+y)/2+D.a*x/3+x^2*D.psi x z) +
    (1-gate x*gate y)*background y/2
  have gb : (fun x => (regularExtension D).g x y z) = fun x => x^2*b x := by
    funext x; dsimp [regularExtension,b,Coupled.loss]; ring
  have gg := gate_smooth
  have ps := (Coupled.slice D z).smooth
  change ContDiff ℝ ∞ (fun x => D.psi x z) at ps
  have hb : ContDiff ℝ ∞ b := by dsimp [b]; fun_prop
  rw [gb,square_times_hessian b hb]
  dsimp [b,regularSlope,background]
  rw [gate_small (by norm_num : |(0:ℝ)| < 1/8)]
  ring

theorem regular_threshold (y : ℝ) : regularSlope y = 2 ↔ y=0 := by
  have hg := gnn y
  have h := gle y
  have hf : 0 < gate y+(1-gate y)/(1+y^2) := by
    rcases eq_or_lt_of_le hg with hh | hh
    · rw [←hh]; positivity
    · exact add_pos_of_pos_of_nonneg hh (div_nonneg (by linarith) (by positivity))
  unfold regularSlope
  constructor
  · intro eqn
    exact (mul_eq_zero.mp (show y*(gate y+(1-gate y)/(1+y^2))=0 by linarith)).resolve_right hf.ne'
  · rintro rfl; simp

theorem regular_crossing : HasDerivAt regularSlope 1 0 := by
  apply ((hasDerivAt_id (0:ℝ)).const_add 2).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually_lt_const (by norm_num : |(0:ℝ)| < 1/8)] with y hy
  simp [regularSlope,gate_small hy]

/-- Globally positive sharpness even below threshold. -/
theorem regularSlope_pos (y : ℝ) : 0 < regularSlope y := by
  have gg := gnn y
  have ge := gle y
  have h : regularSlope y = gate y*(2+y)+(1-gate y)*background y := by
    dsimp [regularSlope,background]; ring
  rw [h]
  by_cases z : gate y = 0
  · simpa [z] using bg_pos y
  · have a := (abs_le.mp (gate_support z)).1
    exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne gg (Ne.symm z)) (by linarith))
      (mul_nonneg (by linarith) (bg_pos y).le)

/-- A pure quadratic example with precisely the same regular global threshold. -/
def regularQuadratic : Loss pureCoeff where
  g x y _ := regularSlope y*x^2/2
  smooth := by
    have gg := gate_smooth
    unfold regularSlope
    fun_prop (disch := first | positivity | (intro x; positivity))
  nonnegative x y z := div_nonneg (mul_nonneg (regularSlope_pos y).le (sq_nonneg x)) (by norm_num)
  valley := by simp
  localForm x y z hx hy := by simp [pureCoeff,Coupled.loss,regularSlope,gate_small hy]

theorem quadratic_hessian (y z : ℝ) :
    deriv (deriv (fun x => regularQuadratic.g x y z)) 0 = regularSlope y := by
  have hh := square_times_hessian (fun _ => regularSlope y/2) contDiff_const
  have f : (fun x => regularQuadratic.g x y z) = fun x => x^2*(regularSlope y/2) := by
    funext x; dsimp [regularQuadratic]; ring
  rw [f,hh]; ring

#print axioms regular_hessian
#print axioms regular_threshold
#print axioms regular_crossing
#print axioms quadratic_hessian
end EoS.Realization

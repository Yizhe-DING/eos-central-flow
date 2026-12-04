module
public import EoS.R5FlatVectorCenter
public import EoS.R5ConeEntryLayer

/- Target: identify the stable graph and its forcing with the frozen
effective quartic coefficient. Progress: solve the projected Hessian
equation and estimate its response. Next: transport the graph along GD. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Slaving
open Flat Flat.Spectrum
open scoped ContDiff
variable {m q : ℕ}

def coupling (D : Flat.Data m q) (y : Vec m) :=
  (1/2:ℝ) • perp D y (cubicVector D y)

def drive (D : Flat.Data m q) (y : Vec m) :=
  perp D y (VectorCenter.normalGrad D.h (y,0))

def force (D : Flat.Data m q) (ε x : ℝ) (y : Vec m) :=
  x^2 • coupling D y + ε • drive D y

def graph (D : Flat.Data m q) (ε x : ℝ) (y : Vec m) :=
  -(hessian D y).inverse (force D ε x y)

/-- One Cartesian operator works across all changing stable spaces. -/
def linear (D : Flat.Data m q) (y : Vec m) :=
  (ContinuousLinearMap.id ℝ _ - topProjector D y).comp
    (ContinuousLinearMap.id ℝ _ - hessian D y)

theorem graph_equation (D : Flat.Data m q) (ε x : ℝ) (y : Vec m) (hy : y ∈ D.openSet) :
    hessian D y (graph D ε x y) = -force D ε x y := by
  rw [graph,map_neg,(VectorCenter.normal_invertible D y hy).self_apply_inverse]

private theorem ortho (D : Flat.Data m q) (y : Vec m) (hy : y ∈ D.openSet) (u : Vec (q+1)) :
    inner ℝ (D.v y) (perp D y u) = 0 := by
  simp [perp,inner_sub_right,real_inner_smul_right,D.unit y hy]

private theorem unit_perp_norm (D : Flat.Data m q) (y : Vec m) (hy : y ∈ D.openSet) (u : Vec (q+1)) :
    ‖perp D y u‖ ≤ ‖u‖ := by
  let v := D.v y
  let x := inner ℝ v u
  let w := perp D y u
  have split : x • v+w=u := by simp [v,x,w,perp]
  have orth : inner ℝ (x • v) w = 0 := by rw [real_inner_smul_left,ortho D y hy]; simp
  have pyth := norm_add_sq_real (x • v) w
  rw [orth,split] at pyth
  change ‖w‖ ≤ ‖u‖
  nlinarith only [pyth,norm_nonneg u,norm_nonneg w,sq_nonneg ‖x • v‖]

theorem linear_contraction (D : Flat.Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    ‖linear D y‖ ≤ 1-D.gap := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr D.gap_le_one)
  intro z
  change ‖perp D y (z-hessian D y z)‖ ≤ _
  exact (Flat.Stable.linear_contraction D y hy z).trans (mul_le_mul_of_nonneg_left
    (unit_perp_norm D y hy z) (sub_nonneg.mpr D.gap_le_one))

private theorem force_orth (D : Flat.Data m q) (ε x : ℝ) (y : Vec m) (hy : y ∈ D.openSet) :
    inner ℝ (D.v y) (force D ε x y) = 0 := by
  simp [force,coupling,drive,inner_add_right,real_inner_smul_right,ortho D y hy]

theorem graph_orth (D : Flat.Data m q) (ε x : ℝ) (y : Vec m) (hy : y ∈ D.openSet) :
    inner ℝ (D.v y) (graph D ε x y) = 0 := by
  let w := graph D ε x y
  have sm : ContDiff ℝ ∞ (fun z => D.g (y,z)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have sym : inner ℝ (hessian D y (D.v y)) w = inner ℝ (hessian D y w) (D.v y) := by
    rw [hessian_inner,hessian_inner]; exact sm.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  have ge : hessian D y w = -force D ε x y := graph_equation D ε x y hy
  rw [hessian_eq D y (D.v y),D.eig y hy,real_inner_smul_left,ge,inner_neg_left,
    real_inner_comm (D.v y) (force D ε x y),force_orth D ε x y hy,neg_zero] at sym
  exact (mul_eq_zero.mp sym).resolve_left (show 0 < D.s y by linarith [D.top_sep y hy,D.gap_le_one]).ne'

/-- The order-two graph is the exact fixed vector of the frozen affine
stable update, also when the stable space has dimension zero. -/
theorem graph_fixed (D : Flat.Data m q) (ε x : ℝ) (y : Vec m) (hy : y ∈ D.openSet) :
    linear D y (graph D ε x y)-force D ε x y = graph D ε x y := by
  change perp D y (graph D ε x y-hessian D y (graph D ε x y))-_ = _
  rw [graph_equation D ε x y hy,sub_neg_eq_add,perp,inner_add_right,
    graph_orth D ε x y hy,force_orth D ε x y hy]
  simp

/-- The spectral gap controls the aperture required by the slaved graph. -/
theorem graph_bound (D : Flat.Data m q) {ε : ℝ} (he : 0 ≤ ε) (x : ℝ) (y : Vec m) (hy : y ∈ D.openSet) :
    ‖graph D ε x y‖ ≤ (max ‖coupling D y‖ ‖drive D y‖/D.gap)*(ε+x^2) := by
  let g := graph D ε x y
  let c := max ‖coupling D y‖ ‖drive D y‖
  have h := norm_sub_le (linear D y g) (force D ε x y)
  have fix : linear D y g - force D ε x y = g := graph_fixed D ε x y hy
  rw [fix] at h
  have lin := ((linear D y).le_opNorm g).trans (mul_le_mul_of_nonneg_right
    (linear_contraction D y hy) (norm_nonneg _))
  have small : ‖force D ε x y‖ ≤ c*(ε+x^2) := by
    calc _ ≤ ‖x^2 • coupling D y‖+‖ε • drive D y‖ := norm_add_le _ _
         _ ≤ x^2*c + ε*c := by
           simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x),abs_of_nonneg he]
           exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg x))
             (mul_le_mul_of_nonneg_left (le_max_right ..) he)
         _ = _ := by ring
  change ‖g‖ ≤ (c/D.gap)*(ε+x^2)
  rw [div_mul_eq_mul_div,le_div_iff₀ D.gap_pos]
  nlinarith only [h,lin,small]

/-- Substitution of the x² graph into the cubic critical gradient gives the
effective quartic coefficient in the frozen geometric formula. -/
theorem effective_quartic (D : Flat.Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    (deriv^[4] (fun t : ℝ => D.g (y,t • D.v y))) 0 / 6 +
      2*inner ℝ (coupling D y) (graph D 0 1 y) = 4*psiEff D y := by
  let a := coupling D y
  let H := hessian D y
  have inv := VectorCenter.normal_invertible D y hy
  have f : normalBlock D.g y = H := (funext (hessian_eq D y)).symm
  have pre : Function.invFun H a = H.inverse a := by
    have eqn : H (H.inverse a) = a := inv.self_apply_inverse a
    calc _ = Function.invFun H (H (H.inverse a)) := congrArg (Function.invFun H) eqn.symm
         _ = _ := Function.leftInverse_invFun inv.injective _
  have eqg : graph D 0 1 y = -H.inverse a := by simp [graph,force,H,a]
  change _ + 2*inner ℝ a (graph D 0 1 y) = 4*(_-inner ℝ a (Function.invFun (normalBlock D.g y) a)/2)
  rw [eqg,f,pre,inner_neg_right]
  ring

#print axioms graph_equation
#print axioms linear_contraction
#print axioms graph_fixed
#print axioms graph_bound
#print axioms effective_quartic
end EoS.R5.Cone.Slaving

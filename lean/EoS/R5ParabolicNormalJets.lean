module
public import EoS.R5FermiParabolicWitnessStatement
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Normal jets of the one-dimensional quartic obtained by pulling the
parabolic-cylinder potential back along a straight unit normal. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ParabolicTilt
open Flat (Vec)

def polyNormal (s a b : ℝ) (x : Vec 1) : ℝ := s/2*(x 0)^2 + a*(x 0)^3 + b*(x 0)^4

private abbrev cp : Vec 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) 0
@[local simp] private theorem cp_val (w : Vec 1) : cp w = w 0 := rfl
private theorem pr_deriv (x : Vec 1) : fderiv ℝ (fun z : Vec 1 => z 0) x = cp := cp.hasFDerivAt.fderiv
@[local fun_prop] private theorem pr_diff (x : Vec 1) : DifferentiableAt ℝ (fun z : Vec 1 => z 0) x := cp.differentiableAt

theorem normal_first (s a b : ℝ) (x w : Vec 1) : fderiv ℝ (polyNormal s a b) x w =
    (s * x 0 + 3*a*(x 0)^2 + 4*b*(x 0)^3)*w 0 := by
  unfold polyNormal
  simp (disch := fun_prop) only [fderiv_fun_add,fderiv_fun_mul,fderiv_fun_pow,pr_deriv,
    add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, cp_val]
  simp
  ring

theorem normal_second (s a b : ℝ) (x w v : Vec 1) : Flat.hess (polyNormal s a b) x w v =
    (s + 6*a*x 0 + 12*b*(x 0)^2)*w 0*v 0 := by
  simp only [Flat.hess,normal_first]
  simp (disch := fun_prop) only [fderiv_fun_add,fderiv_fun_mul,fderiv_fun_pow,pr_deriv,
    add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, cp_val]
  simp
  ring

theorem normal_flat (s a b : ℝ) : polyNormal s a b 0 = 0 ∧ Flat.grad (polyNormal s a b) 0 = 0 := by
  refine ⟨by simp [polyNormal],?_⟩
  ext i; change fderiv ℝ (polyNormal s a b) 0 _ = _; simp [normal_first]

def normalAxis : Vec 1 := EuclideanSpace.single 0 1
@[simp] theorem normalAxis_zero : normalAxis 0 = 1 := by simp [normalAxis,EuclideanSpace.single]
@[simp] theorem normalAxis_norm : ‖normalAxis‖ = 1 := by simp [normalAxis, EuclideanSpace.single]

theorem orth_axis {w : Vec 1} (h : inner ℝ normalAxis w = 0) : w = 0 := by
  simp [normalAxis, EuclideanSpace.inner_single_left] at h
  ext i; fin_cases i; exact h

theorem normal_block (g : Flat.Pt 2 0 → ℝ) (y : Vec 2) (s a b : ℝ)
    (hg : (fun x => g (y,x)) = polyNormal s a b) : Flat.normalBlock g y normalAxis = s • normalAxis := by
  ext i; fin_cases i
  change Flat.hess (fun x => g (y,x)) 0 normalAxis (EuclideanSpace.single 0 1) = _
  rw [hg, normal_second]; simp [normalAxis, EuclideanSpace.single]

theorem normal_origin_jets (D : Flat.Data 2 0) (hg : (fun x => D.g (0,x)) = polyNormal 2 0 0)
    (hv : D.v 0 = normalAxis) : Flat.phi D 0 = 0 ∧ Flat.psiEff D 0 = 0 := by
  have cubic : Flat.cubicVector D 0 = 0 := by
    ext i
    change fderiv ℝ (fun z => Flat.hess (fun x => D.g (0,x)) z (D.v 0) (D.v 0)) 0 _ = _
    simp [hg,hv,normal_second]
  have ray : (fun t : ℝ => D.g (0,t • D.v 0)) = fun t => t^2 := by
    funext t; have h := congrFun hg (t • D.v 0)
    simpa [hv,polyNormal] using h
  have quartic : (deriv^[4] (fun t : ℝ => D.g (0,t • D.v 0))) 0 = 0 := by
    rw [ray,← iteratedDeriv_eq_iterate]
    norm_num [iteratedDeriv_fun_pow_zero]
  simp [Flat.phi,Flat.psiEff,cubic,Flat.perp,quartic]

#print axioms normal_origin_jets
end EoS.R5.ParabolicTilt

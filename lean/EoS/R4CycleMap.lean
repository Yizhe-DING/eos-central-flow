module

public import EoS.R4CycleBranchStatement
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section
noncomputable section
namespace EoS.R4.Branch
open Filter Topology
open scoped ContDiff

abbrev slice (f : Plane → ℝ) (r : ℝ) := f (r,0)
def rem (D : Data) (p : Plane) := D.B (p.1,(p.2,0))
def bx (D : Data) (p : Plane) := fderiv ℝ (rem D) p (1,0)
def br (D : Data) (p : Plane) := fderiv ℝ (rem D) p (0,1)

theorem slice_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (slice f) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

theorem deriv_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv (slice f)) :=
  (contDiff_infty_iff_deriv.mp (slice_smooth hf)).2

theorem rem_smooth (D : Data) : ContDiff ℝ ∞ (rem D) :=
  D.smoothB.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))

theorem bx_smooth (D : Data) : ContDiff ℝ ∞ (bx D) :=
  ((rem_smooth D).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem br_smooth (D : Data) : ContDiff ℝ ∞ (br D) :=
  ((rem_smooth D).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

def mult (D : Data) (p : Plane) : ℝ :=
  let x := p.1
  let r := p.2
  1-slice D.s r-3*slice D.φ r*x-4*slice D.ψ r*x^2-5*x^3*rem D p-x^4*bx D p

def normalForce (D : Data) (p : Plane) : ℝ :=
  let x := p.1
  let r := p.2
  deriv (slice D.s) r/2+deriv (slice D.φ) r*x+deriv (slice D.ψ) r*x^2+x^3*br D p

theorem smooth_mult (D : Data) : ContDiff ℝ ∞ (mult D) := by
  have hs := slice_smooth D.smoothS
  have hp := slice_smooth D.smoothPhi
  have hψ := slice_smooth D.smoothPsi
  have hr := rem_smooth D
  have hx := bx_smooth D
  have s := D.smoothS
  have φ := D.smoothPhi
  have ψ := D.smoothPsi
  unfold mult slice
  fun_prop (disch := assumption)

theorem smooth_force (D : Data) : ContDiff ℝ ∞ (normalForce D) := by
  have hs := deriv_smooth D.smoothS
  have hp := deriv_smooth D.smoothPhi
  have hψ := deriv_smooth D.smoothPsi
  have hr := br_smooth D
  unfold normalForce
  fun_prop (disch := assumption)

theorem step (D : Data) (ε x r : ℝ) : planar D ε (x,r) =
    (x*mult D (x,r), r-ε*deriv (slice D.h) r-x^2*normalForce D (x,r)) := by
  have remD := ((rem_smooth D).differentiable (by simp)).differentiableAt (x:=(x,r)) |>.hasFDerivAt
  have dxB : HasDerivAt (fun v => D.B (v,(r,0))) (bx D (x,r)) x := by
    exact remD.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x r))
  have drB : HasDerivAt (fun v => D.B (x,(v,0))) (br D (x,r)) r := by
    exact remD.comp_hasDerivAt r ((hasDerivAt_const r x).prodMk (hasDerivAt_id r))
  have d {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) := ((slice_smooth hf).differentiable (by simp)).differentiableAt (x:=r) |>.hasDerivAt
  let X := hasDerivAt_id x
  have dx := (((((((X.pow 2).const_mul (D.s (r,0))).div_const 2).add ((X.pow 3).const_mul (D.φ (r,0)))).add
    ((X.pow 4).const_mul (D.ψ (r,0)))).add ((X.pow 5).mul dxB)).add_const (ε*D.h (r,0)))
  have dy := ((((((d D.smoothS).mul_const (x^2)).div_const 2).add ((d D.smoothPhi).mul_const (x^3))).add
    ((d D.smoothPsi).mul_const (x^4))).add (drB.const_mul (x^5))).add ((d D.smoothH).const_mul ε)
  have a : HasDerivAt (fun v => loss D ε v r 0) _ x := dx
  have b : HasDerivAt (fun v => loss D ε x v 0) _ r := dy
  simp only [planar,gd,a.deriv,b.deriv,mult,normalForce,rem,slice,Pi.pow_apply,id_eq]
  congr 1 <;> ring

def amp (D : Data) (v : ℝ × Plane) := v.2.1*mult D (v.1*v.2.1,v.2.2)
def inc (D : Data) (v : ℝ × Plane) := -deriv (slice D.h) v.2.2-v.2.1^2*normalForce D (v.1*v.2.1,v.2.2)

def next (D : Data) (v : ℝ × Plane) : Plane := (amp D v,v.2.2+v.1^2*inc D v)
def residual (D : Data) (v : ℝ × Plane) : Plane :=
  (amp D (v.1,next D v)-v.2.1,inc D v+inc D (v.1,next D v))

theorem smooth_amp (D : Data) : ContDiff ℝ ∞ (amp D) := by
  have hm := smooth_mult D
  unfold amp; fun_prop (disch := assumption)

theorem smooth_next (D : Data) : ContDiff ℝ ∞ (inc D) ∧ ContDiff ℝ ∞ (next D) := by
  have hf := smooth_force D
  have hh := deriv_smooth D.smoothH
  have hm := smooth_amp D
  have hi : ContDiff ℝ ∞ (inc D) := by unfold inc; fun_prop (disch := assumption)
  exact ⟨hi,by unfold next; fun_prop (disch := assumption)⟩

theorem smooth_residual (D : Data) : ContDiff ℝ ∞ (residual D) := by
  have ha := smooth_amp D
  obtain ⟨hi,hn⟩ := smooth_next D
  unfold residual; fun_prop (disch := assumption)

theorem scaled_step (D : Data) (t a r : ℝ) :
    planar D (t^2) (t*a,r)=(t*(next D (t,(a,r))).1,(next D (t,(a,r))).2) := by
  rw [step]; simp only [next,amp,inc]; congr 1 <;> ring

theorem zero_residual (D : Data) (a r : ℝ) : residual D (0,(a,r)) =
    ((((1-slice D.s r)^2)-1)*a,
     -2*deriv (slice D.h) r - (1+(1-slice D.s r)^2)*a^2*deriv (slice D.s) r/2) := by
  simp [residual,next,inc,amp,mult,normalForce]; constructor <;> ring

end EoS.R4.Branch

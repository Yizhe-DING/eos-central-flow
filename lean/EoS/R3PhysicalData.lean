module

public import EoS.R3CircleCalculus
public import EoS.R3ChartCoords
public import EoS.R3DifferentialStatement
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open Set Filter Topology
open scoped ContDiff

def rootB (p : CircleState) := Real.sqrt p.1
def displacement (p : CircleState) := p.2.1-center p.1 1
def wellFrame (p : CircleState) : CircleState :=
  (p.1,chartG (displacement p),p.2.2/rootB p)

def ray (p e : CircleState) (s : ℝ) := p+s • e
def rootDot (p e : CircleState) := e.1/(2*rootB p)
def frameDot (p e : CircleState) : CircleState :=
  (e.1, deriv chartG (displacement p)*(e.2.1-e.1/(2*(rootB p)^2)),
    e.2.2/rootB p - (wellFrame p).2.2*e.1/(2*(rootB p)^2))

theorem frame_smooth : ContDiffOn ℝ ∞ wellFrame positiveCylinder := by
  have hc := chart_smooth
  unfold wellFrame displacement rootB center
  fun_prop (disch := intros p hp; change 0<p.1 at hp; positivity)

theorem root_smooth : ContDiffOn ℝ ∞ rootB positiveCylinder :=
  contDiff_fst.contDiffOn.sqrt (fun p hp => (show 0<p.1 from hp).ne')

theorem root_positive {p : CircleState} (hp : p ∈ positiveCylinder) :
    0 < rootB p := Real.sqrt_pos.mpr hp

theorem root_sq {p : CircleState} (hp : p ∈ positiveCylinder) :
    (rootB p)^2 = p.1 := Real.sq_sqrt (show 0 ≤ p.1 from le_of_lt hp)

theorem root_along {p : CircleState} (hp : p ∈ positiveCylinder) (e : CircleState) :
    HasDerivAt (fun s => rootB (ray p e s)) (rootDot p e) 0 := by
  have hb : 0 < p.1 := hp
  have h := ((hasDerivAt_id (0:ℝ)).mul_const e.1).const_add p.1
  have H := h.sqrt (by dsimp; linarith : p.1+id (0:ℝ)*e.1 ≠ 0)
  convert H using 1
  · rfl
  · dsimp [rootDot,rootB]; simp

theorem frame_along {p : CircleState} (hp : p ∈ positiveCylinder) (e : CircleState) :
    HasDerivAt (fun s => wellFrame (ray p e s)) (frameDot p e) 0 := by
  have hb : 0 < p.1 := hp
  have hr := root_positive hp
  have hr2 := root_sq hp
  have hb' := ((hasDerivAt_id (0:ℝ)).mul_const e.1).const_add p.1
  have hl' := ((hasDerivAt_id (0:ℝ)).mul_const e.2.1).const_add p.2.1
  have hu' := ((hasDerivAt_id (0:ℝ)).mul_const e.2.2).const_add p.2.2
  have hk := ((hb'.const_mul 2).log (by dsimp; simp; exact ne_of_gt hb)).div_const 2
  have hw : HasDerivAt (fun s => displacement (ray p e s))
      (e.2.1-e.1/(2*(rootB p)^2)) 0 := by
    convert (hl'.sub hk) using 1
    · ext s; simp [displacement,ray,center]
    · dsimp; simp only [one_mul,zero_mul,add_zero,hr2]; field_simp
  have hq : HasDerivAt (fun s => chartG (displacement (ray p e s)))
      (deriv chartG (displacement p)*(e.2.1-e.1/(2*(rootB p)^2))) 0 := by
    simpa [ray,Function.comp_def] using ((chart_smooth.differentiable (by simp) _).hasDerivAt.comp 0 hw)
  have hy : HasDerivAt (fun s => (ray p e s).2.2 / rootB (ray p e s))
      (e.2.2/rootB p-(wellFrame p).2.2*e.1/(2*(rootB p)^2)) 0 := by
    have hh := hu'.div (root_along hp e) (by simpa [ray] using hr.ne')
    convert hh using 1
    · rfl
    · dsimp [wellFrame,ray,rootDot]; simp; field_simp
  change HasDerivAt (fun s => ((ray p e s).1,chartG (displacement (ray p e s)),
    (ray p e s).2.2/rootB (ray p e s))) _ _
  convert (hb'.prodMk (hq.prodMk hy)) using 1 <;> first | rfl | simp [frameDot]

theorem eval_along {f : CircleState → ℝ} {p : CircleState}
    (hf : DifferentiableAt ℝ f p) (e : CircleState) :
    HasDerivAt (fun s => f (ray p e s)) (fderiv ℝ f p e) 0 := by
  have der : HasDerivAt (ray p e) e 0 := by
    change HasDerivAt (fun s : ℝ => p+s • e) e 0
    simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const e).const_add p)
  simpa [ray,Function.comp_def] using
    (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 der (by simp [ray]))

theorem frame_force {p : CircleState} (hp : p ∈ positiveCylinder) :
    drive p.1 p.2.1 = -p.1*(wellFrame p).2.1*deriv chartG (displacement p) := by
  have hb : 0<p.1 := hp
  let w := displacement p
  have A := density_recip w
  have B := chart_force w
  have H : chartG w*deriv chartG w = Real.exp (2*w)-1 := by
    nlinarith only [congrArg (· * deriv chartG w) B, congrArg ((Real.exp (2*w)-1) * ·) A]
  have hw : 2*w = 2*p.2.1 - Real.log (2*p.1) := by dsimp [w,displacement,center]; rw [div_one]; ring
  rw [hw,Real.exp_sub,Real.exp_log (by positivity)] at H
  change p.1-Real.exp (2*p.2.1)/2 = -p.1*chartG w*deriv chartG w
  rw [show -p.1*chartG w*deriv chartG w = -p.1*(chartG w*deriv chartG w) by ring,H]
  field_simp; ring

theorem fast_frame {p : CircleState} (hp : p ∈ positiveCylinder) :
    frameDot p (phaseField p) =
      (rootB p*deriv chartG (displacement p)) • angularVector (wellFrame p) := by
  have h := frame_force hp
  have hr := root_positive hp
  have sq := root_sq hp
  change drive p.1 p.2.1 = -p.1*chartG (displacement p)*deriv chartG (displacement p) at h
  dsimp [frameDot,phaseField,angularVector,wellFrame]
  rw [h]; simp only [zero_div,mul_zero,sub_zero]
  ext <;> dsimp <;> field_simp; nlinarith only [sq,
    congrArg (· * (chartG (displacement p)*deriv chartG (displacement p))) sq]


end EoS.R3.Action

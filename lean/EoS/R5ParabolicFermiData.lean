module
public import EoS.R5ParabolicGeometry
public import EoS.R5ParabolicNormalJets
public import EoS.R5FermiLocalTube

/-! Concrete Fermi data for the parabola times a line, restricted to an
open rectangular tube at the origin. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ParabolicTilt
open Flat (Vec Pt)
open Flat.Witness (vec2 vec3 embed factor curvedG)
open Set
open scoped ContDiff Topology

def valleySharp (y : Vec 2) := factor (y 1)*(1+(abscissa y)^2)
def bend (y : Vec 2) := (abscissa y)^2 / (2*(curveSpeed (abscissa y))^2)
def normalCubic (y : Vec 2) := -(factor (y 1)*curveSpeed (abscissa y)*bend y)
def normalQuartic (y : Vec 2) := factor (y 1)/2*(bend y)^2
def pullG (p : Pt 2 0) := polyNormal (valleySharp p.1) (normalCubic p.1) (normalQuartic p.1) p.2

@[local fun_prop] private theorem coord_smooth {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (fun y : Vec n => y i) := (coord i).contDiff
@[fun_prop] theorem valleySharp_smooth : ContDiff ℝ ∞ valleySharp := by unfold valleySharp factor; fun_prop
@[fun_prop] theorem bend_smooth : ContDiff ℝ ∞ bend := by
  unfold bend; fun_prop (disch := intro y; exact mul_ne_zero (by norm_num) (pow_ne_zero _ (curveSpeed_pos _).ne'))
@[fun_prop] theorem normalCubic_smooth : ContDiff ℝ ∞ normalCubic := by unfold normalCubic factor; fun_prop
@[fun_prop] theorem normalQuartic_smooth : ContDiff ℝ ∞ normalQuartic := by unfold normalQuartic factor; fun_prop
@[fun_prop] theorem pullG_smooth : ContDiff ℝ ∞ pullG := by unfold pullG polyNormal; fun_prop
@[fun_prop] theorem curvedG_smooth : ContDiff ℝ ∞ curvedG := by unfold curvedG factor; fun_prop
@[fun_prop] theorem tilt_smooth : ContDiff ℝ ∞ tilt := by unfold tilt Flat.Witness.curvedH factor; fun_prop

theorem pullG_eq (p : Pt 2 0) : curvedG (tubeMap p) = pullG p := by
  let u := abscissa p.1
  let l := curveSpeed u
  let x := p.2 0
  have hl : 0 < l := curveSpeed_pos _
  have he : l^2 = 1+u^2 := curveSpeed_sq _
  have res : u^2/2 + x*(1/l) - (u+x*(-u/l))^2/2 = l*x-bend p.1*x^2 := by
    change u^2/2 + x*(1/l) - (u+x*(-u/l))^2/2 = l*x-(u^2/(2*l^2))*x^2
    field_simp [hl.ne']; linear_combination -2*x*l*(he)
  change factor (p.1 1 + x*0)*(u^2/2+x*(1/l)-(u+x*(-u/l))^2/2)^2/2 = _
  rw [res]; simp only [mul_zero,add_zero]
  change _ = (factor (p.1 1)*(1+u^2))/2*x^2 + (-(factor (p.1 1)*l*bend p.1))*x^3 + (factor (p.1 1)/2*bend p.1^2)*x^4
  rw [← he]; ring

theorem sharp_sep (y : Vec 2) : 1 < valleySharp y := by
  have hf : 1 < factor (y 1) := by unfold factor; nlinarith [sq_nonneg (y 1 + 1/2)]
  unfold valleySharp
  nlinarith [mul_nonneg (le_trans (by norm_num) hf.le) (sq_nonneg (abscissa y))]

def flatModel (U : Set (Vec 2)) (hU : IsOpen U) : Flat.Data 2 0 where
  g := pullG
  h := tilt ∘ tubeMap
  openSet := U
  isOpen := hU
  smoothG := pullG_smooth
  smoothH := tilt_smooth.comp tubeMap_smooth
  s := valleySharp
  smoothS := valleySharp_smooth.contDiffOn
  v := fun _ => normalAxis
  gap := 1
  gap_pos := by norm_num
  gap_le_one := le_rfl
  flat y _ := normal_flat _ _ _
  unit _ _ := normalAxis_norm
  eig y _ := normal_block pullG y (valleySharp y) (normalCubic y) (normalQuartic y) rfl
  top_sep y _ := by linarith only [sharp_sep y]
  stable y _ w hw := by rw [orth_axis hw]; simp

theorem exists_data : ∃ D : FermiCore.Data 2 0 3,
    0 ∈ D.flat.openSet ∧ D.flat.g = pullG ∧ D.flat.h = tilt ∘ tubeMap ∧
    D.flat.v = (fun _ => normalAxis) ∧ D.flat.s = valleySharp ∧
    D.metric = Robust.euclideanMetric D.flat.openSet ∧ D.g = curvedG ∧ D.h = tilt ∧ D.gamma = position := by
  obtain ⟨U,hU,h0,_,r,hr,e,hsrc,ef,es⟩ := FermiCore.local_tube tubeMap tubeMap_smooth
    tubeDerivativeEquiv tube_full_rank Set.univ Filter.univ_mem
  let D : FermiCore.Data 2 0 3 := {
    flat := flatModel U hU
    metric := Robust.euclideanMetric U
    gamma := position
    frame := normalFrame
    gamma_smooth := position_smooth.contDiffOn
    frame_smooth := normalFrame_smooth.contDiffOn
    orthogonal := fun y _ u w => position_orthogonal y u w
    induced := fun y _ u v => position_induced y u v
    chart := e
    radius := r
    radius_pos := hr
    source_eq := hsrc
    chart_eq := fun p _ => congrFun ef p
    inverse_smooth := es
    g := curvedG
    h := tilt
    g_smooth := curvedG_smooth.contDiffOn
    h_smooth := tilt_smooth.contDiffOn
    pull_g := fun p _ => (congrArg curvedG (congrFun ef p)).trans (pullG_eq p)
    pull_h := fun p _ => congrArg tilt (congrFun ef p) }
  exact ⟨D,h0,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms exists_data
end EoS.R5.ParabolicTilt

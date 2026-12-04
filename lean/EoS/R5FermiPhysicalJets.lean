module
public import EoS.R5FermiCoreStatement
public import EoS.R5FlatSharpStep
public import EoS.R5FermiIdentities

/-! R5-04. First radial jets of the actual Euclidean gradient step in the
supplied Fermi tube. No diagonalization or orientation of the frame is used. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Set Filter
open scoped ContDiff Topology
variable {m q d : ℕ}

theorem chart_smooth (D : Data m q d) {p : Pt m q} (hp : p∈D.chart.source) :
    ContDiffAt ℝ ∞ D.chart p := by
  have hp' := hp
  rw [D.source_eq] at hp'
  have sg := D.gamma_smooth.contDiffAt (D.flat.isOpen.mem_nhds hp'.1)
  have sn := D.frame_smooth.contDiffAt (D.flat.isOpen.mem_nhds hp'.1)
  apply ((sg.comp p contDiffAt_fst).add ((sn.comp p contDiffAt_fst).clm_apply contDiffAt_snd)).congr_of_eventuallyEq
  filter_upwards [D.chart.open_source.mem_nhds hp] with u hu
  exact D.chart_eq u hu

theorem fiber_translation (D : Data m q d) {p : Pt m q} {b : Vec (q+1)}
    (hp : p∈D.chart.source) (hb : (p.1,p.2+b)∈D.chart.source) :
    D.chart.symm (D.chart p+D.frame p.1 b) = (p.1,p.2+b) := by
  rw [D.chart_eq p hp,add_assoc,← map_add,← D.chart_eq _ hb,D.chart.left_inv hb]

/-- Pullback equality along the normal fiber gives an exact equality of
physical gradient covectors for every tilt, at every source point. -/
theorem normal_gradient (D : Data m q d) {p : Pt m q} (hp : p∈D.chart.source)
    (ε : ℝ) (u : Vec (q+1)) :
    inner ℝ (Flat.grad (fun z => D.g z+ε*D.h z) (D.chart p)) (D.frame p.1 u) =
    inner ℝ (Flat.grad (fun z => Flat.loss D.flat ε (p.1,z)) p.2) u := by
  let f := fun z => D.g z+ε*D.h z
  have inTarget : D.chart.target ∈ 𝓝 (D.chart p) := D.chart.open_target.mem_nhds (D.chart.map_source hp)
  have smooth : ContDiffAt ℝ ∞ f (D.chart p) := (D.g_smooth.contDiffAt inTarget).add (contDiffAt_const.mul (D.h_smooth.contDiffAt inTarget))
  have deriv := ((D.frame p.1).toContinuousLinearMap.hasFDerivAt (x:=p.2)).const_add (D.gamma p.1)
  have F : HasFDerivAt f (fderiv ℝ f (D.chart p)) (D.gamma p.1+D.frame p.1 p.2) := by
    rw [← D.chart_eq p hp]
    exact (smooth.differentiableAt (by simp : (∞:WithTop ℕ∞) ≠ 0)).hasFDerivAt
  have Df := (F.comp p.2 deriv).fderiv
  have U : ∀ᶠ z : Vec (q+1) in 𝓝 p.2, (p.1,z) ∈ D.chart.source :=
    (continuous_const.prodMk continuous_id).continuousAt (D.chart.open_source.mem_nhds hp)
  have eq : (fun z => f (D.gamma p.1+D.frame p.1 z)) =ᶠ[𝓝 p.2]
      (fun z => Flat.loss D.flat ε (p.1,z)) := by
    filter_upwards [U] with z hz
    dsimp [f,Flat.loss]
    rw [← D.chart_eq _ hz,D.pull_g _ hz,D.pull_h _ hz]
  rw [Flat.grad_pairing,Flat.grad_pairing,← eq.fderiv_eq]
  exact (congrArg (fun L : _ →L[ℝ] ℝ => L u) Df).symm

/-- The derivative of the full physical chart on the zero section has exactly
the base and orthonormal normal blocks, without a moving-frame correction. -/
theorem chart_deriv_zero (D : Data m q d) {y : Vec m} (hy : y∈D.flat.openSet)
    (u : Pt m q) :
    fderiv ℝ D.chart (y,0) u = fderiv ℝ D.gamma y u.1 + D.frame y u.2 := by
  let p : Pt m q := (y,0)
  have hp : p∈D.chart.source := D.source_eq ▸ ⟨hy,Metric.mem_ball_self D.radius_pos⟩
  have sg := (D.gamma_smooth.contDiffAt (D.flat.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have sn := (D.frame_smooth.contDiffAt (D.flat.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have g := sg.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜:=ℝ))
  have n := sn.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜:=ℝ))
  have h := g.add (n.clm_apply (hasFDerivAt_snd (𝕜:=ℝ)))
  have eq : D.chart =ᶠ[𝓝 p] (fun z => D.gamma z.1 + D.frame z.1 z.2) := by
    filter_upwards [D.chart.open_source.mem_nhds hp] with z hz
    exact D.chart_eq z hz
  have fd := eq.fderiv_eq (𝕜:=ℝ)
  change HasFDerivAt (fun z => D.gamma z.1 + D.frame z.1 z.2) _ p at h
  rw [h.fderiv] at fd
  rw [fd]
  simp [p]

/-- Every ambient test vector splits into one tangent and one normal
component. The coordinates come from the given inverse chart. -/
theorem span_at_zero (D : Data m q d) {y : Vec m} (hy : y∈D.flat.openSet) (b : Vec d) :
    ∃ (u : Vec m) (η : Vec (q+1)), b = fderiv ℝ D.gamma y u + D.frame y η := by
  let p : Pt m q := (y,0)
  let z := D.chart p
  have hp : p∈D.chart.source := D.source_eq ▸ ⟨hy,Metric.mem_ball_self D.radius_pos⟩
  have hz : z∈D.chart.target := D.chart.map_source hp
  have eq : D.chart ∘ D.chart.symm =ᶠ[𝓝 z] id := by
    filter_upwards [D.chart.open_target.mem_nhds hz] with z h
    exact D.chart.right_inv h
  have eq' := eq.fderiv_eq (𝕜:=ℝ)
  have atp : D.chart.symm z=p := D.chart.left_inv hp
  have dchart := (chart_smooth D hp).differentiableAt (by simp)
  have dinv := (D.inverse_smooth.contDiffAt (D.chart.open_target.mem_nhds hz)).differentiableAt (by simp)
  rw [fderiv_comp _ (atp.symm ▸ dchart) dinv,fderiv_id] at eq'
  let a := fderiv ℝ D.chart.symm z b
  refine ⟨a.1,a.2,?_⟩
  have val := congrArg (fun L : Vec d →L[ℝ] Vec d => L b) eq'
  change fderiv ℝ D.chart (D.chart.symm z) a = b at val
  rw [atp,chart_deriv_zero D hy] at val
  exact val.symm

#print axioms chart_smooth
#print axioms fiber_translation
#print axioms normal_gradient
#print axioms chart_deriv_zero
#print axioms span_at_zero
end EoS.R5.FermiCore

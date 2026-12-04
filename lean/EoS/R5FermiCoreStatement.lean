module
public import EoS.R5ConeStatement
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Bounded-depth physical claims on a Fermi tube for original Euclidean
losses. The coordinate potentials need agree with the pullbacks only on the
tube. The normal frame need not diagonalize the stable block. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Set
open scoped ContDiff
variable {m q d : ℕ}

structure Data (m q d : ℕ) where
  flat : Flat.Data m q
  metric : Robust.Metric m flat.openSet
  gamma : Vec m → Vec d
  frame : Vec m → (Vec (q+1) →ₗᵢ[ℝ] Vec d)
  gamma_smooth : ContDiffOn ℝ ∞ gamma flat.openSet
  frame_smooth : ContDiffOn ℝ ∞ (fun y => (frame y).toContinuousLinearMap) flat.openSet
  orthogonal : ∀ y ∈ flat.openSet, ∀ u v,
    inner ℝ (fderiv ℝ gamma y u) (frame y v) = 0
  induced : ∀ y ∈ flat.openSet, ∀ u v, Robust.pairing metric y u v =
    inner ℝ (fderiv ℝ gamma y u) (fderiv ℝ gamma y v)
  chart : OpenPartialHomeomorph (Pt m q) (Vec d)
  radius : ℝ
  radius_pos : 0 < radius
  source_eq : chart.source = flat.openSet ×ˢ Metric.ball 0 radius
  chart_eq : ∀ p ∈ chart.source, chart p = gamma p.1 + frame p.1 p.2
  inverse_smooth : ContDiffOn ℝ ∞ chart.symm chart.target
  g : Vec d → ℝ
  h : Vec d → ℝ
  g_smooth : ContDiffOn ℝ ∞ g chart.target
  h_smooth : ContDiffOn ℝ ∞ h chart.target
  pull_g : ∀ p ∈ chart.source, g (chart p) = flat.g p
  pull_h : ∀ p ∈ chart.source, h (chart p) = flat.h p

def gd (D : Data m q d) (ε : ℝ) (z : Vec d) : Vec d :=
  z - Flat.grad (fun v => D.g v + ε*D.h v) z

def reference (D : Data m q d) : Robust.Data m q :=
  ⟨D.flat,D.metric,fun _ _ => 0,Robust.zero_admissible D.flat⟩

def remainder (D : Data m q d) (ε : ℝ) (p : Pt m q) : Pt m q :=
  D.chart.symm (gd D ε (D.chart p)) - Robust.step (reference D) ε p

def asCone (D : Data m q d) : Cone.Data m q := ⟨D.flat,D.metric,remainder D⟩

/-- This predicate may be used for a local computation in an eigenframe.
The physical theorem quantifies over the supplied normal frame. -/
def Adapted (D : Data m q d) : Prop :=
  ∀ y ∈ D.flat.openSet, D.flat.v y = EuclideanSpace.single (0 : Fin (q+1)) 1

def IsometricCoordinates (D : Data m q d) : Prop :=
  ∀ y ∈ D.flat.openSet, D.metric.gram y = ContinuousLinearEquiv.refl ℝ (Vec m)

def orbit (D : Data m q d) (ε : ℝ) (p : Pt m q) (k : ℕ) : Vec d :=
  (gd D ε)^[k] (D.chart p)

def displacement (D : Data m q d) (z : Vec d) : Vec d :=
  z - D.gamma (D.chart.symm z).1

/-- A common pair of constants for the three estimates is equivalent to taking
their maximum and the minimum of the three step-size thresholds. -/
def CoreOn (D : Data m q d) : Prop :=
  ∀ T Y, 0 ≤ T → Cone.Flow (asCone D) T Y → ∀ B M : ℝ, 0 ≤ B → 0 ≤ M →
  ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E p, 0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M →
  p ∈ D.chart.source → Flat.Entry D.flat B ε E (Y 0) p →
  (∀ k : ℕ, k*ε ≤ T →
    let z := orbit D ε p k
    let a := D.chart.symm z
    z ∈ D.chart.target ∧ ‖z-D.gamma (Y (k*ε))‖ ≤ C*Real.sqrt (ε*(1+E)) ∧
    0 < Flat.amplitude D.flat ε a ∧
    |Cone.action (asCone D) ε a - Cone.action (asCone D) ε p *
      Real.exp (∫ t in (0:ℝ)..(k*ε), Cone.kappa (asCone D) (Y t))| ≤ C*Real.sqrt ε) ∧
  (∀ k L : ℕ, 0 < L → ((k+L : ℕ) : ℝ)*ε ≤ T → ∀ u w : Vec d, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
    let y := Y (k*ε)
    let v := D.frame y (D.flat.v y)
    let moment := ∑ j ∈ Finset.range L,
      let n := displacement D (orbit D ε p (k+j))
      inner ℝ u n * inner ℝ w n
    |moment/(L*ε) - Cone.sigma2 (asCone D) y * inner ℝ u v * inner ℝ w v| ≤
      C*(Real.sqrt ε + 1/(L*Real.sqrt ε) + L*ε))

def FlatCoreStatement : Prop := ∀ m q d : ℕ, 1 ≤ m → ∀ D : Data m q d,
  IsometricCoordinates D → CoreOn D

def CoreStatement : Prop := ∀ m q d : ℕ, 1 ≤ m → ∀ D : Data m q d, CoreOn D

end EoS.R5.FermiCore

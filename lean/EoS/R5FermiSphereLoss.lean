module
public import EoS.R5FermiSphereGeometry
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Goal: realize the experimental radial loss and tilt in the unit sphere tube.
Progress: scalar cutoff, normal Hessian, spectral data and physical pullbacks.
Next: combine these data with the conformal metric and the local inverse. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.SphereWitness
open Flat (Vec Pt)
open Flat.Witness (vec2 vec3)
open scoped ContDiff

def sharp (y : Vec 2) := 2 + sphere y 2 - 3/5
def tilt (y : Vec 2) := -(sphere y 2-3/5)-(4/5)*sphere y 1
def quadratic (p : Pt 2 0) := sharp p.1*(p.2 0)^2/2

theorem smooth_sharp : ContDiff ℝ ∞ sharp := by
  have h := (coord (n:=3) 2).contDiff.comp smooth_sphere
  exact (contDiff_const.add h).sub contDiff_const

theorem smooth_tilt : ContDiff ℝ ∞ tilt := by
  have h1 := (coord (n:=3) 1).contDiff.comp smooth_sphere
  have h2 := (coord (n:=3) 2).contDiff.comp smooth_sphere
  exact (h2.sub contDiff_const).neg.sub (contDiff_const.mul h1)

theorem smooth_quadratic : ContDiff ℝ ∞ quadratic :=
  ((smooth_sharp.comp contDiff_fst).mul (((coord 0).contDiff.comp contDiff_snd).pow 2)).div_const 2

theorem dquadratic (y : Vec 2) (z w : Vec 1) :
    fderiv ℝ (fun x => quadratic (y,x)) z w = sharp y * z 0 * w 0 := by
  have h := ((((coord (n:=1) 0).hasFDerivAt (x:=z)).pow 2).const_mul (sharp y)).mul_const (2 : ℝ)⁻¹
  change fderiv ℝ (fun x : Vec 1 => sharp y*(coord 0 x)^2*(2 : ℝ)⁻¹) z w = _
  rw [h.fderiv]; simp [coord]; ring

theorem normal_quadratic (y : Vec 2) (w : Vec 1) :
    Flat.normalBlock quadratic y w = sharp y • w := by
  ext i
  fin_cases i
  change fderiv ℝ (fun z : Vec 1 => fderiv ℝ (fun x => quadratic (y,x)) z w) 0 _ = _
  simp_rw [dquadratic]
  have h := (((coord (n:=1) 0).hasFDerivAt (x:=0)).const_mul (sharp y)).mul_const (w 0)
  change fderiv ℝ (fun z : Vec 1 => sharp y*(coord 0 z)*(w 0)) 0 _ = _
  rw [h.fderiv]; simp [coord,EuclideanSpace.single]; ring

def axis : Vec 1 := EuclideanSpace.single 0 1

def flatData (U : Set (Vec 2)) (hU : IsOpen U) (sep : ∀ y ∈ U, 1 < sharp y) : Flat.Data 2 0 where
  g := quadratic
  h := fun p => tilt p.1
  openSet := U
  isOpen := hU
  smoothG := smooth_quadratic
  smoothH := smooth_tilt.comp contDiff_fst
  s := sharp
  smoothS := smooth_sharp.contDiffOn
  v := fun _ => axis
  gap := 1
  gap_pos := by norm_num
  gap_le_one := le_rfl
  flat y _ := by
    refine ⟨by simp [quadratic],?_⟩
    ext i; change fderiv ℝ (fun x => quadratic (y,x)) 0 _ = _; simp [dquadratic]
  unit _ _ := by simp [axis]
  eig y _ := normal_quadratic y axis
  top_sep y hy := by norm_num; exact sep y hy
  stable y _ w hw := by
    have zero : w=0 := by
      ext i; fin_cases i; simpa [axis,EuclideanSpace.inner_single_left] using hw
    simp [zero,normal_quadratic]

def cutoff : ContDiffBump (1 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
theorem cutoff_zero {r : ℝ} (hr : r ≤ 1/2) : cutoff r = 0 := by
  apply cutoff.zero_of_le_dist
  change 1/2 ≤ dist r 1
  rw [Real.dist_eq,abs_of_nonpos (by linarith)]; linarith
theorem cutoff_one {r : ℝ} (hr : r ∈ Set.Ioo (3/4 : ℝ) (5/4)) : cutoff r = 1 := by
  apply cutoff.one_of_mem_closedBall
  change dist r 1 ≤ 1/4
  rw [Real.dist_eq,abs_le]; constructor <;> linarith [hr.1,hr.2]

def lossG (z : Vec 3) := cutoff ‖z‖ * ((2 + z 2 / ‖z‖ - 3/5) * (‖z‖-1)^2/2)
def lossH (z : Vec 3) := cutoff ‖z‖ * (-(z 2 / ‖z‖-3/5) - (4/5)*(z 1 / ‖z‖))

theorem smooth_losses {z : Vec 3} (nz : z ≠ 0) :
    ContDiffAt ℝ ∞ lossG z ∧ ContDiffAt ℝ ∞ lossH z := by
  have hn : ContDiffAt ℝ ∞ (fun w : Vec 3 => ‖w‖) z := contDiffAt_norm ℝ nz
  have hc := cutoff.contDiff.contDiffAt.comp z hn
  have hv := (coord (n:=3) 1).contDiff.contDiffAt.div hn (norm_ne_zero_iff.mpr nz)
  have hu := (coord (n:=3) 2).contDiff.contDiffAt.div hn (norm_ne_zero_iff.mpr nz)
  exact ⟨hc.mul ((((contDiffAt_const.add hu).sub contDiffAt_const).mul ((hn.sub contDiffAt_const).pow 2)).div_const 2),
    hc.mul ((hu.sub contDiffAt_const).neg.sub (contDiffAt_const.mul hv))⟩

theorem radial_pull (p : Pt 2 0) (h : ‖p.2‖ < 1/4) :
    tube p ≠ 0 ∧ lossG (tube p) = quadratic p ∧ lossH (tube p) = tilt p.1 := by
  rw [norm_one_dim, abs_lt] at h
  have pos : 0 < 1+p.2 0 := by linarith [h.1]
  have normT : ‖tube p‖ = 1+p.2 0 := by simp [tube,norm_smul,unit_sphere,Real.norm_eq_abs,abs_of_pos pos]
  have chi := cutoff_one (r:=1+p.2 0) ⟨by linarith [h.1],by linarith [h.2]⟩
  refine ⟨norm_ne_zero_iff.mp (by rw [normT]; exact pos.ne'),?_,?_⟩
  · rw [lossG,normT,chi]; simp [tube,quadratic,sharp,pos.ne']
  · rw [lossH,normT,chi]; simp [tube,tilt,pos.ne']

end EoS.R5.FermiCore.SphereWitness

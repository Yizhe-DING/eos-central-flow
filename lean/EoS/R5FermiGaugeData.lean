module

public import EoS.R5FlatStatement
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Realize the pulled-back rotating-frame example in the frozen flat data,
including its entrance, center flow and chart Euler step. -/

@[expose] public section
noncomputable section

namespace EoS.R5.FermiGauge.Model
open EoS.R5.Flat
open EoS.R5.Flat.Witness (vec2)
open scoped ContDiff

def sharp (y : Vec 2) := 2+y 0+(y 0)^2
def g (p : Pt 2 1) := sharp p.1*(p.2 0)^2/2 + (p.2 1)^2/2
def h (p : Pt 2 1) := -p.1 0/2-p.1 1
def axis : Vec 2 := EuclideanSpace.single 0 1

private abbrev cp {n : ℕ} (i : Fin n) : Vec n →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
private theorem dcoord {n : ℕ} (i : Fin n) (z : Vec n) : fderiv ℝ (fun v : Vec n => v i) z = cp i :=
  (cp i).hasFDerivAt.fderiv
@[local simp] private theorem cp_val {n : ℕ} (i : Fin n) (v : Vec n) : cp i v = v i := rfl

theorem normal_dir (y z w : Vec 2) :
    fderiv ℝ (fun v => g (y,v)) z w = sharp y*z 0*w 0 + z 1*w 1 := by
  unfold g
  simp (disch := fun_prop) only [div_eq_mul_inv, fderiv_fun_add, fderiv_fun_mul,
    fderiv_fun_pow, dcoord, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, cp_val]
  norm_num
  ring

theorem actual_block (y w : Vec 2) :
    normalBlock g y w = vec2 (sharp y*w 0) (w 1) := by
  ext i
  change fderiv ℝ (fun z => fderiv ℝ (fun v => g (y,v)) z w) 0 (EuclideanSpace.single i 1) = _
  simp_rw [normal_dir]
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_mul, dcoord, add_apply,
    smul_apply, smul_eq_mul, cp_val]
  fin_cases i <;> norm_num [vec2, EuclideanSpace.single, PiLp.single_apply]
  ring

def data : Data 2 1 where
  g := g
  h := h
  openSet := Set.univ
  isOpen := isOpen_univ
  smoothG := by unfold g sharp; fun_prop
  smoothH := by unfold h; fun_prop
  s := sharp
  smoothS := (show ContDiff ℝ ∞ sharp by unfold sharp; fun_prop).contDiffOn
  v := fun _ => axis
  gap := 1
  gap_pos := by norm_num
  gap_le_one := le_rfl
  flat := by
    intro y _
    refine ⟨by simp [g], ?_⟩
    ext i
    change fderiv ℝ (fun v => g (y,v)) 0 (EuclideanSpace.single i 1) = 0
    simp [normal_dir]
  unit := by simp [axis, EuclideanSpace.single, PiLp.norm_single]
  eig := by
    intro y _
    rw [actual_block]
    ext i
    fin_cases i <;> simp [vec2, axis, EuclideanSpace.single]
  top_sep := by
    intro y _
    unfold sharp
    nlinarith [sq_nonneg (y 0 + 1/2)]
  stable := by
    intro y _ w hw
    have hz : w 0 = 0 := by simpa [axis, EuclideanSpace.inner_single_left] using hw
    have hb : normalBlock g y w = w := by
      rw [actual_block, hz]
      ext i
      fin_cases i <;> simp [vec2, hz]
    rw [hb, real_inner_self_eq_norm_sq]
    norm_num

def center (t : ℝ) : Vec 2 := t • EuclideanSpace.single 1 1
def seed (x w : ℝ) : Pt 2 1 := (0,vec2 x w)

private theorem center_vec (t : ℝ) : center t = vec2 0 t := by
  ext i
  fin_cases i <;> simp [center, vec2, EuclideanSpace.single]

private theorem grad_s (y : Vec 2) : grad sharp y = vec2 (1+2*y 0) 0 := by
  ext i
  change fderiv ℝ sharp y (EuclideanSpace.single i 1) = _
  unfold sharp
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_pow, dcoord, add_apply,
    smul_apply, smul_eq_mul, nsmul_eq_mul, cp_val]
  fin_cases i <;> norm_num [vec2, EuclideanSpace.single, PiLp.single_apply]

private theorem grad_h (y : Vec 2) : grad (hV data) y = vec2 (-1/2) (-1) := by
  ext i
  change fderiv ℝ (fun v : Vec 2 => -v 0/2-v 1) y (EuclideanSpace.single i 1) = _
  simp (disch := fun_prop) only [div_eq_mul_inv, fderiv_fun_sub, fderiv_fun_neg,
    fderiv_fun_mul, dcoord, sub_apply, cp_val]
  fin_cases i <;> norm_num [vec2, EuclideanSpace.single, PiLp.single_apply]

theorem center_coeffs (t : ℝ) :
    data.s (center t)=2 ∧ slope data (center t)=1 ∧ sigma2 data (center t)=1 ∧
    flowField data (center t)=EuclideanSpace.single 1 1 := by
  have gs : grad data.s (center t) = axis := by
    change grad sharp (center t) = axis
    rw [grad_s, center_vec]
    ext i; fin_cases i <;> norm_num [vec2, axis, EuclideanSpace.single, PiLp.single_apply]
  have sl : slope data (center t)=1 := by simp [EoS.R5.Flat.slope, gs, axis, EuclideanSpace.single, PiLp.norm_single]
  have sg : sigma2 data (center t)=1 := by
    rw [sigma2, sl, b, gs, grad_h]
    norm_num [axis, EuclideanSpace.inner_single_left, vec2]
  refine ⟨?_, sl, sg, ?_⟩
  · change sharp (center t) = 2
    rw [center_vec]
    norm_num [sharp, vec2]
  · rw [flowField, grad_h, gs, sg]
    ext i; fin_cases i <;> norm_num [vec2, axis, EuclideanSpace.single, PiLp.single_apply]

theorem center_flow (T : ℝ) : Flow data T center := by
  intro t _
  obtain ⟨hs, sl, sg, hf⟩ := center_coeffs t
  refine ⟨Set.mem_univ _, hs, sl.symm ▸ zero_lt_one, sg.symm ▸ zero_lt_one, ?_⟩
  rw [hf]
  have hc : HasDerivAt center (EuclideanSpace.single (1:Fin 2) (1:ℝ)) t := by
    let L : ℝ →L[ℝ] Vec 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
    have heq : center = ⇑L := rfl
    rw [heq]
    convert L.hasDerivAt using 1
    simp [L]
  exact hc.hasDerivWithinAt

theorem entry {t w : ℝ} (ht : 0<t) (hw : |w| ≤ t^2) :
    Entry data 1 (t^2) 0 (center 0) (seed t w) := by
  have hperp : perp data (seed t w).1 (seed t w).2 = EuclideanSpace.single 1 w := by
    unfold perp
    change vec2 t w - inner ℝ axis (vec2 t w) • axis = _
    rw [show inner ℝ axis (vec2 t w) = t by simp [axis, EuclideanSpace.inner_single_left, vec2]]
    ext i
    fin_cases i <;> simp [axis, vec2, EuclideanSpace.single]
  have hg : grad (fun x => data.h ((seed t w).1,x)) 0 = 0 := by
    ext i
    change fderiv ℝ (fun _ : Vec 2 => -((0:Vec 2) 0)/2-((0:Vec 2) 1)) 0 (EuclideanSpace.single i 1) = 0
    simp
  refine ⟨Set.mem_univ _, ?_, ?_, ?_⟩
  · simp [seed, center]
  · simpa [hperp, EuclideanSpace.single, PiLp.norm_single] using hw
  · unfold amplitude
    rw [hg]
    simp [data, seed, axis, EuclideanSpace.inner_single_left, vec2,
      Real.sqrt_sq ht.le, abs_of_pos ht]

theorem chart_y_step (ε : ℝ) (p : Pt 2 1) : ((gd data ε p).1) 1 = p.1 1 + ε := by
  change p.1 1 - fderiv ℝ (fun v : Vec 2 => sharp v*(p.2 0)^2/2 + (p.2 1)^2/2 + ε*(-v 0/2-v 1)) p.1
    (EuclideanSpace.single 1 1) = _
  unfold sharp
  simp (disch := fun_prop) only [div_eq_mul_inv, fderiv_fun_add, fderiv_fun_sub, fderiv_fun_neg,
    fderiv_fun_mul, fderiv_fun_pow, dcoord, add_apply, sub_apply, neg_apply,
    smul_apply, smul_eq_mul, nsmul_eq_mul, cp_val]
  norm_num [EuclideanSpace.single, PiLp.single_apply]

end EoS.R5.FermiGauge.Model

module
public import EoS.R5ConeCapContinuation
public import EoS.R5ConeDriftFields

/-! Goal: estimate the physical action from the scaled physical phase, for
arbitrary regular compact coefficients. Progress: joint smoothness, bounds
and Lipschitz comparison. Next: initialize the odd subsequence. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Confinement
open Flat (Vec Pt)
open ConeMetric.Fields R3.Action
open Set
open scoped ContDiff
variable {m q : ℕ}

abbrev Observation (m : ℕ) := Vec m × ℝ × ℝ

def coordinates (D : Data m q) (δ : ℝ) (p : Pt m q) : Observation m :=
  (p.1,Flat.amplitude D.flat (δ^2) p/δ,(D.flat.s p.1-2)/δ)

private def readout (D : Data m q) (z : Observation m) : ℝ :=
  a D z.1 * phaseArea (b D z.1,Real.log z.2.1,z.2.2/a D z.1)

private theorem readout_value (D : Data m q) {δ : ℝ} (hd : 0<δ) {p : Pt m q}
    (hy : p.1∈regular D) :
    readout D (coordinates D δ p) = action D (δ^2) p := by
  have sp : 0 < sigma2 D p.1 :=
    div_pos (mul_pos (by norm_num) hy.2.1) (sq_pos_of_pos hy.2.2)
  change _ = Robust.action (reference D) (δ^2) p
  rw [ConeAction.action_scale (reference D) (δ^2) p hy.2.2 sp,Real.sqrt_sq hd.le]
  rfl

theorem observation_bounds (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ regular D)
    {A : ℝ} (hA : 1≤A) :
    ∃ (L : NNReal) (M : ℝ), 0<M ∧ ∀ δ p, 0<δ → δ≤1 → PhaseBox D K A δ p →
      |action D (δ^2) p|≤M ∧ ∀ q, PhaseBox D K A δ q →
      |action D (δ^2) q-action D (δ^2) p|≤L*‖coordinates D δ q-coordinates D δ p‖ := by
  have Ap : 0<A := by linarith
  obtain ⟨F,hF,bb⟩ := Critical.signed_field_bounds D.flat hk (fun y hy => (sub hy).1)
  let S : Set (Observation m) := K ×ˢ Icc (1/A) (A+F) ×ˢ Icc (-A) A
  have hs : IsCompact S := hk.prod (isCompact_Icc.prod isCompact_Icc)
  have sm (z : Observation m) (hz : z∈S) : ContDiffAt ℝ ∞ (readout D) z := by
    obtain ⟨sa,sb,_,_⟩ := scales_smooth D (sub hz.1)
    have sa' := sa.comp (f:=Prod.fst) z contDiffAt_fst
    have sb' := sb.comp (f:=Prod.fst) z contDiffAt_fst
    have nz : 0<z.2.1 := (one_div_pos.mpr Ap).trans_le hz.2.1.1
    have pos : 0<b D z.1 := div_pos
      (div_pos (mul_pos (by norm_num) (sub hz.1).2.1) (sq_pos_of_pos (sub hz.1).2.2)) (by norm_num)
    have sw : ContDiffAt ℝ ∞ (fun w : Observation m => (b D w.1,Real.log w.2.1,w.2.2/a D w.1)) z :=
      sb'.prodMk ((contDiffAt_snd.fst.log nz.ne').prodMk (contDiffAt_snd.snd.div sa' (sub hz.1).2.2.ne'))
    exact sa'.mul ((physical_differentials.1.contDiffAt (cylinder_open.mem_nhds pos)).comp z sw)
  obtain ⟨L,lip⟩ : ∃ L, LipschitzOnWith L (readout D) S := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
    intro z hz
    obtain ⟨J,U,mem,hl⟩ := ((sm z hz).of_le (by simp : (1:WithTop ℕ∞)≤∞)).exists_lipschitzOnWith
    exact ⟨J,U,mem_nhdsWithin_of_mem_nhds mem,hl⟩
  obtain ⟨M,bd⟩ := hs.bddAbove_image lip.continuousOn.abs
  have inside {δ : ℝ} {p : Pt m q} (hd : 0<δ) (d1 : δ≤1) (box : PhaseBox D K A δ p) :
      coordinates D δ p ∈ S := by
    have amp := physical_amplitude D.flat hd p
    have upper : Flat.amplitude D.flat (δ^2) p/δ ≤ A+F := by
      rw [←amp]
      apply (abs_sub ..).trans
      rw [abs_div,abs_of_pos hd,abs_mul,abs_of_pos hd]
      have x := (abs_real_inner_le_norm (D.flat.v p.1) p.2).trans
        (by simpa [D.flat.unit p.1 (sub box.1).1] using box.2.1)
      exact add_le_add ((div_le_iff₀ hd).mpr x)
        ((mul_le_mul_of_nonneg_left (bb p.1 box.1).2.2 hd.le).trans (mul_le_of_le_one_left (by linarith) d1))
    have sh : |(D.flat.s p.1-2)/δ|≤A := by rw [abs_div,abs_of_pos hd]; exact (div_le_iff₀ hd).mpr box.2.2.1
    exact ⟨box.1,⟨box.2.2.2,upper⟩,abs_le.mp sh⟩
  refine ⟨L,max 1 M,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro δ p hd d1 bp
  have hp := inside hd d1 bp
  rw [←readout_value D hd (sub bp.1)]
  refine ⟨(bd (mem_image_of_mem _ hp)).trans (le_max_right ..),?_⟩
  intro q bq
  rw [←readout_value D hd (sub bq.1)]
  exact lip.norm_sub_le (inside hd d1 bq) hp

#print axioms observation_bounds
end EoS.R5.Cone.Confinement

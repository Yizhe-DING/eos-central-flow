module

public import EoS.R4NoiseStatement
public import EoS.NoiseR3Gaussian
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section
noncomputable section
namespace EoS.R4.Noise

open MeasureTheory ProbabilityTheory Filter Topology EoS.Delay EoS.NoiseR3
open scoped ENNReal

private theorem finite_path (ε : ℝ) (k : ℕ) :
    Continuous (fun t : ℝ × (ℕ → ℝ) => (path ε t.1 t.2 k).x) ∧
    Continuous (fun t : ℝ × (ℕ → ℝ) => (path ε t.1 t.2 k).y) := by
  induction k with
  | zero => exact ⟨continuous_const,continuous_const⟩
  | succ k ih =>
    simp only [path,step_eq]
    exact ⟨(((continuous_const.add ih.2).add (ih.2.pow 2)).neg.mul ih.1).add
      (continuous_fst.mul ((continuous_apply k).comp continuous_snd)),
      (ih.2.add continuous_const).sub (((continuous_const.add (continuous_const.mul ih.2)).mul
      (ih.1.pow 2)).div_const _)⟩

private theorem zero_path (N : ℕ) (ξ : ℕ → ℝ) (k : ℕ) :
    path (εN N) 0 ξ k = orbit N k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [path,orbit,ih,zero_mul,add_zero]

private theorem finite_grid (N k : ℕ) (cap : ℝ) (hc : 0 < cap)
    (tol : ℝ≥0∞) (htol : 0 < tol)
    (hy₀ : 1/128 ≤ (orbit N k).y - projectedY ((k:ℝ)*εN N)) :
    ∃ ν : ℝ, (0 < ν ∧ ν ≤ cap) ∧
    1-tol ≤ gaussianNoise {ξ | 1/256 ≤ (path (εN N) ν ξ k).y -
          projectedY ((k:ℝ)*εN N)} := by
  let ε := εN N
  let a (j : ℕ) := cap*(1/((j:ℝ)+1))
  have az : Tendsto a atTop (𝓝 0) := by
    simpa [a] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul cap
  let P (j : ℕ) (ξ : ℕ → ℝ) := (path ε (a j) ξ k).y
  let y := (orbit N k).y
  have C := (finite_path ε k).2
  have meas (j : ℕ) : Continuous (P j) :=
    C.comp (show Continuous (fun ξ : ℕ → ℝ => (a j,ξ)) from continuous_const.prodMk continuous_id)
  have conv (ξ : ℕ → ℝ) : Tendsto (fun j => P j ξ) atTop (𝓝 y) := by
    have hu : Tendsto (fun j => (a j,ξ)) atTop (𝓝 ((0:ℝ),ξ)) :=
      az.prodMk_nhds tendsto_const_nhds
    have hv := (C.tendsto ((0:ℝ),ξ)).comp hu
    change Tendsto (fun j => P j ξ) atTop (𝓝 ((path (εN N) 0 ξ k).y)) at hv
    rwa [zero_path] at hv
  have prob : TendstoInMeasure gaussianNoise P atTop (fun _ => y) :=
    tendstoInMeasure_of_tendsto_ae (fun j => (meas j).aestronglyMeasurable) (ae_of_all _ conv)
  have limit := tendstoInMeasure_iff_dist.mp prob (1/256) (by norm_num)
  obtain ⟨j,hj⟩ := (limit.eventually (gt_mem_nhds htol)).exists
  let bad := {ξ | (1/256:ℝ) ≤ dist (P j ξ) y}
  have mb : MeasurableSet bad := measurableSet_le measurable_const ((meas j).dist continuous_const).measurable
  have hy : 1/128 ≤ y-projectedY ((k:ℝ)*ε) := hy₀
  refine ⟨a j,⟨by dsimp [a]; positivity, ?_⟩,?_⟩
  · apply mul_le_of_le_one_right hc.le
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  · calc
      1-tol ≤ 1-gaussianNoise bad := tsub_le_tsub_left (le_of_lt hj) _
      _ = gaussianNoise badᶜ := (prob_compl_eq_one_sub mb).symm
      _ ≤ _ := by
        apply measure_mono
        intro ξ hξ
        have hclose : dist (P j ξ) y < 1/256 := lt_of_not_ge hξ
        rw [Real.dist_eq,abs_lt] at hclose
        change 1/256 ≤ P j ξ-projectedY ((k:ℝ)*ε)
        linarith [hclose.1]

private theorem grid (n : ℕ) :
    ∃ ν : ℝ, (0 < ν ∧ ν ≤ εN (n+1)*Real.exp (-(1/εN (n+1))^2)) ∧
    1-1/(n+2:ℝ≥0∞) ≤ gaussianNoise {ξ | 1/256 ≤ (path (εN (n+1)) ν ξ (17*(n+1))).y -
          projectedY ((17*(n+1):ℕ)*εN (n+1))} := by
  apply finite_grid
  · unfold εN
    positivity
  · simp
  · exact ((delay_lower_bound (n+1) (Nat.succ_pos n)).2 _ (le_refl _) (by omega)).1

/-- At fixed slow time 17/64, positive superexponentially small Gaussian noise preserves delay. -/
theorem weak_noise_delay : WeakNoiseDelay := by
  choose ν hp hs using grid
  refine ⟨ν,hp,?_,hs⟩
  have shr : Tendsto (fun n : ℕ => εN (n+1)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const 64
    simp only [zero_div] at h
    apply h.congr
    intro n
    simp [εN]
    ring
  have root := Real.continuous_sqrt.continuousAt.tendsto.comp shr
  rw [Real.sqrt_zero] at root
  apply squeeze_zero (fun n => by have h := (hp n).1; positivity) _ root
  intro n
  have he : 0 < εN (n+1) := by unfold εN; positivity
  have hv := (hp n).2.trans (mul_le_of_le_one_right he.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))
  apply (div_le_iff₀ (Real.sqrt_pos.mpr he)).mpr
  simpa [Real.mul_self_sqrt he.le] using hv

/-- All data and the nonzero initial transverse amplitude occur at the first positive grid. -/
theorem weak_noise_instance : (orbit 1 0).x ≠ 0 ∧ s (orbit 1 0).y < 2 ∧
    ∃ ν : ℝ, 0 < ν ∧ 1/2 ≤ gaussianNoise {ξ | 1/256 ≤
      (path (εN 1) ν ξ 17).y - projectedY ((17:ℝ)*εN 1)} := by
  obtain ⟨ν,hpos,hprob⟩ := grid 0
  refine ⟨delay_instance.1,by norm_num [orbit,s],ν,hpos.1,?_⟩
  norm_num at hprob ⊢
  exact hprob

example : type_of% weak_noise_delay = WeakNoiseDelay := rfl
#print axioms weak_noise_delay
#print axioms weak_noise_instance
end EoS.R4.Noise

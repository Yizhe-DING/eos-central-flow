module
public import EoS.R5FlatMixedJet
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Mixed
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every mixed derivative is taken with the valley base point held fixed. -/
def leading (f : Y × X → ℝ) (n : ℕ) (y : Y) : StableForm X n :=
  (n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n (fun v => f (y,v)) 0

private theorem partial_tensor (f : Y × X → ℝ) (hf : ContDiff ℝ ∞ f) (n : ℕ) (y : Y) :
    iteratedFDeriv ℝ n (fun v => f (y,v)) 0 =
      (iteratedFDeriv ℝ n f (y,0)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ Y X) := by
  let L := ContinuousLinearMap.inr ℝ Y X
  let g := fun z : Y × X => f ((y,0)+z)
  have hc : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have same : (fun v => f (y,v)) = g ∘ L := by
    funext v
    simp [g,L]
  rw [same,L.iteratedFDeriv_comp_right hc _ (by simp)]
  simp [g,L,iteratedFDeriv_comp_add_left]

theorem leading_smooth (f : Y × X → ℝ) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (leading f n) := by
  let T : StableForm (Y × X) n →L[ℝ] StableForm X n :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => ContinuousLinearMap.inr ℝ Y X)
  have ht : ContDiff ℝ ∞ T := ContinuousLinearMap.contDiff (𝕜:=ℝ)
    (E:=StableForm (Y × X) n) (F:=StableForm X n) T
  have sm : ContDiff ℝ ∞ (fun y : Y => T (iteratedFDeriv ℝ n f (y,0))) :=
    ht.comp ((hf.iteratedFDeriv_right (by simp : (∞:WithTop ℕ∞) + n ≤ ∞)).comp
      (contDiff_id.prodMk contDiff_const))
  change ContDiff ℝ ∞ (fun y : Y => (n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n (fun v => f (y,v)) 0)
  simp_rw [partial_tensor f hf]
  exact sm.const_smul _

private theorem leading_on_ray (f : X → ℝ) (hf : ContDiff ℝ ∞ f) (n : ℕ) (v : X) :
    iteratedDeriv n (fun t : ℝ => f (t • v)) 0 = iteratedFDeriv ℝ n f 0 (fun _ => v) := by
  let L : ℝ →L[ℝ] X := ContinuousLinearMap.toSpanSingleton ℝ v
  change iteratedDeriv n (f ∘ L) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right hf 0 (by simp)]
  simp [L]

private theorem derivative_factor {n : ℕ} (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) :
    iteratedDeriv n (fun t => t^n*r t) 0 = n.factorial*r 0 := by
  have hp : ContDiffAt ℝ n (fun t : ℝ => t^n) 0 := contDiffAt_id.pow n
  rw [iteratedDeriv_fun_mul hp (hr.of_le (by simp)).contDiffAt]
  rw [Finset.sum_eq_single n]
  · rw [iteratedDeriv_fun_pow_zero]
    simp
  · intro b _ hbn
    rw [iteratedDeriv_fun_pow_zero]
    simp [hbn]
  · simp

/-- If the physical defect has exact radial order n, its rescaled value at zero
is the diagonal of the full order-n Taylor tensor, including the neutral slot. -/
theorem leading_diagonal {f : Y × X → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (y : Y) (v : X) (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r)
    (factor : ∀ t : ℝ, f (y,t • v) = t^n*r t) :
    leading f n y (fun _ => v) = r 0 := by
  let g := fun w => f (y,w)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.prodMk contDiff_id)
  have eqn : (fun t : ℝ => g (t • v)) = (fun t => t^n*r t) := funext factor
  have der := congrArg (fun h => iteratedDeriv n h 0) eqn
  change iteratedDeriv n (fun t : ℝ => g (t • v)) 0 = iteratedDeriv n (fun t => t^n*r t) 0 at der
  rw [leading_on_ray g hg,derivative_factor r hr] at der
  change (n.factorial:ℝ)⁻¹ * iteratedFDeriv ℝ n g 0 (fun _ => v) = _
  rw [der]
  field_simp

#print axioms leading_smooth
#print axioms leading_diagonal
end EoS.R5.Flat.Mixed

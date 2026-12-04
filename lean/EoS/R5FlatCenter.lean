module

public import EoS.R5FlatStatement
public import EoS.R4ActionTaylor
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace EoS.R5.Flat

namespace Center
variable {m q d : ℕ}

private theorem grad_inner (f : Vec d → ℝ) (x v : Vec d) :
    inner ℝ (grad f x) v = fderiv ℝ f x v := by
  have h : grad f x = (InnerProductSpace.toDual ℝ (Vec d)).symm (fderiv ℝ f x) := by
    ext i
    have H := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (x := EuclideanSpace.single i 1) (y := fderiv ℝ f x)
    rw [EuclideanSpace.inner_single_right] at H
    simpa [grad] using H.symm
  rw [h, InnerProductSpace.toDual_symm_apply]

private def dir (f : Vec d → ℝ) (v x : Vec d) : ℝ := fderiv ℝ f x v

private theorem dir_smooth {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (v : Vec d) :
    ContDiff ℝ ∞ (dir f v) :=
  (hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const

private def defect (G H : Vec d → ℝ) (p : ℝ × Vec d) :=
  G (p.1 • p.2) - G 0 - p.1 * (fderiv ℝ G 0 p.2) + p.1*(H (p.1 • p.2)-H 0)

private theorem defect_bound {G H : Vec d → ℝ} (g : ContDiff ℝ ∞ G)
    (h : ContDiff ℝ ∞ H) (B : ℝ) : ∃ L : ℝ, 1 ≤ L ∧ ∀ ε u,
      0 ≤ ε → ε ≤ 1/L → ‖u‖ ≤ B → |defect G H (ε,u)| ≤ L*ε^2 := by
  have sm : ContDiff ℝ ∞ (defect G H) := by unfold defect; fun_prop
  have flat (u : Vec d) : HasDerivAt (fun t => defect G H (t,u)) 0 0 := by
    have ray : HasDerivAt (fun t : ℝ => t • u) u 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const u
    have dG := ((g.differentiable (by simp)).differentiableAt
      (x := (0:ℝ) • u)).hasFDerivAt.comp_hasDerivAt 0 ray
    have dH := ((h.differentiable (by simp)).differentiableAt
      (x := (0:ℝ) • u)).hasFDerivAt.comp_hasDerivAt 0 ray
    simpa [defect, Function.comp_def, Pi.add_def, Pi.sub_def, Pi.mul_def] using (((dG.sub_const (G 0)).sub
      ((hasDerivAt_id (0:ℝ)).mul_const (fderiv ℝ G 0 u))).add
        ((hasDerivAt_id (0:ℝ)).mul (dH.sub_const (H 0))))
  obtain ⟨L,hL,bd⟩ := EoS.R4.Action.compact_flat (g := defect G H)
    isOpen_univ (isCompact_closedBall (0 : Vec d) B) (fun _ _ => mem_univ _)
    sm.contDiffOn 2 (by
      intro u _ j hj
      interval_cases j
      · simp [EoS.R4.Action.timeJet,defect]
      · exact (EoS.R4.Action.timeJet_deriv isOpen_univ sm.contDiffOn 0 0 u (mem_univ _)).unique (flat u))
  refine ⟨L,hL,fun ε u hε hsmall hu => (bd ε u hε hsmall ?_).2⟩
  simpa [Metric.mem_closedBall] using hu

/-- The order-ε critical displacement of the equilibrium, divided by ε.
This quantity only uses the first derivative of the tilt and the critical Hessian eigenvalue. -/
def criticalCenter (D : Data m q) (y : Vec m) : ℝ :=
  -inner ℝ (D.v y) (grad (fun x => D.h (y,x)) 0) / D.s y

/-- At the first-order critical center, the actual Cartesian GD step has at most
quadratic displacement in the current critical direction, uniformly over an
arbitrary bounded set of scaled stable directions. The assertion is local at y. -/
theorem critical_center_step (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) (B : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/L → ∀ w : Vec (q+1),
      ‖w‖ ≤ B → inner ℝ (D.v y) w = 0 →
      let ξ := ε • (criticalCenter D y • D.v y + w)
      |inner ℝ (D.v y) ((gd D ε (y,ξ)).2 - ξ)| ≤ L * ε^2 := by
  let g := fun x => D.g (y,x)
  let h := fun x => D.h (y,x)
  have sg : ContDiff ℝ ∞ g := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have sh : ContDiff ℝ ∞ h := D.smoothH.comp (contDiff_const.prodMk contDiff_id)
  let v := D.v y
  let G := dir g v
  let H := dir h v
  obtain ⟨L,hL,bd⟩ := defect_bound (dir_smooth sg v) (dir_smooth sh v)
    (‖criticalCenter D y • v‖ + B)
  refine ⟨L,hL,?_⟩
  intro ε he hsmall w hw orth
  change inner ℝ v w = 0 at orth
  let X := criticalCenter D y • v + w
  have bound : ‖X‖ ≤ ‖criticalCenter D y • v‖ + B :=
    (norm_add_le _ _).trans (add_le_add le_rfl hw)
  have zeroG : G 0 = 0 := by
    change fderiv ℝ g 0 v = 0
    rw [← grad_inner, (D.flat y hy).2]; simp
  have linG : fderiv ℝ G 0 X = D.s y * inner ℝ v X := by
    rw [← grad_inner]
    change inner ℝ (normalBlock D.g y v) X = _
    rw [D.eig y hy, real_inner_smul_left]
  have spos : 0 < D.s y := by linarith [D.top_sep y hy,D.gap_le_one]
  have size : inner ℝ v v = 1 := by
    rw [real_inner_self_eq_norm_sq, D.unit y hy]; norm_num
  have cval : criticalCenter D y = -(H 0)/D.s y := by
    unfold criticalCenter
    rw [real_inner_comm,grad_inner]
    rfl
  have cancel : fderiv ℝ G 0 X + H 0 = 0 := by
    rw [linG,show inner ℝ v X = criticalCenter D y by
      simp only [X,inner_add_right,real_inner_smul_right,size,mul_one,orth,add_zero],cval]
    field_simp [spos.ne']; ring
  have proj : inner ℝ v ((gd D ε (y,ε • X)).2 - ε • X) = -(G (ε • X) + ε*H (ε • X)) := by
    change inner ℝ v ((ε • X - grad (fun x => loss D ε (y,x)) (ε • X)) - ε • X) = _
    rw [sub_sub_cancel_left,inner_neg_right,real_inner_comm,grad_inner]
    congr 1
    change fderiv ℝ (fun x => g x + ε*h x) (ε • X) v = _
    rw [fderiv_fun_add ((sg.differentiable (by simp)) _) (((sh.differentiable (by simp)) _).const_mul ε),
      fderiv_const_mul ((sh.differentiable (by simp)) _) ε]
    rfl
  change |inner ℝ v ((gd D ε (y,ε • X)).2 - ε • X)| ≤ _
  rw [proj,abs_neg]
  have identity : defect G H (ε,X) = G (ε • X) + ε*H (ε • X) := by
    unfold defect
    rw [zeroG]
    dsimp only
    linear_combination -ε*cancel
  rw [← identity]
  exact bd ε X he hsmall bound

#print axioms critical_center_step

end Center
end EoS.R5.Flat

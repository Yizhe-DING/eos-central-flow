module

public import EoS.R3ExtensionLocal
public import EoS.R3TrackingLocal
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
noncomputable section
namespace EoS.R3.Extension
open EoS.Sliding (Point)
open Filter Topology
open scoped ContDiff

theorem raw_step {A : ℝ → ℝ} (hA : Good A) (D : Data A) (ε : ℝ) (p : Point)
    (hx : |p.x| < D.radius) (hr : |p.r| < D.radius)
    (hj : limited D.b p.x = multiplierError D.b p.x) :
    rawGD D ε p = pertStep D.b A ε p := by
  have eqn (x r z : ℝ) (hx : |x| < D.radius) (hr : |r| < D.radius) :
      rawLoss D ε x r z = loss A ε x r z + x^5*D.b x := by
    unfold rawLoss loss
    rw [D.form x r z hx hr,D.tiltForm r z hr]
    ring
  have ex : (fun x => rawLoss D ε x p.r p.z) =ᶠ[𝓝 p.x]
      (fun x => loss A ε x p.r p.z + x^5*D.b x) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const hx] with x hx'
    exact eqn _ _ _ hx' hr
  have er : (fun r => rawLoss D ε p.x r p.z) =ᶠ[𝓝 p.r]
      (fun r => loss A ε p.x r p.z + p.x^5*D.b p.x) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const hr] with r hr'
    exact eqn _ _ _ hx hr'
  have ez : rawLoss D ε p.x p.r = fun z => loss A ε p.x p.r z + p.x^5*D.b p.x :=
    funext fun _ => eqn _ _ _ hx hr
  have dx : DifferentiableAt ℝ (fun x => loss A ε x p.r p.z) p.x := by
    unfold loss; fun_prop
  have extra := (((hasDerivAt_id p.x).pow 5).mul
    ((D.smoothB.differentiable (by simp) p.x).hasDerivAt))
  have dsum := (dx.hasDerivAt.add extra).deriv
  change deriv (fun v => loss A ε v p.r p.z + v^5*D.b v) p.x = _ at dsum
  let p' := gd A ε p
  have raw : rawGD D ε p =
      {p' with x := p'.x - (5*D.b p.x+p.x*deriv D.b p.x)*p.x^4} := by
    dsimp only [rawGD,p',gd]
    rw [ex.deriv_eq,er.deriv_eq,ez,deriv_add_const,deriv_add_const,
      dsum]
    congr 1; dsimp; ring
  rw [raw]
  dsimp only [p']
  rw [gd_eq_next hA]; dsimp only [pertStep]; rw [hj]
  congr 1; dsimp [next,multiplierError]; ring

theorem extension_transfer (A : ℝ → ℝ) (hA : Good A) (D : Data A) (T : ℝ) (hT : 0 ≤ T) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x : ℝ, 0 < ε → 0 ≤ E →
    |x| = Real.sqrt ε * Real.exp (-E) → ε*(1+E) ≤ μ →
    ∀ k : ℕ, (k:ℝ)*ε ≤ T →
    rawOrbit D ε x k = mapOrbit (pertStep D.b) A ε x k ∧
    |(rawOrbit D ε x k).r| + |(rawOrbit D ε x k).z-(k:ℝ)*ε| ≤
      trackingConstant T * Real.sqrt (ε*(1+E)) := by
  let F := pertStep D.b
  obtain ⟨μ,hμ,H⟩ := tracking_map_budget F (pert_local local_estimate D.smoothB)
    (pert_transport D.b) A hA T hT
  obtain ⟨v,hv,V⟩ := error_near_zero D.smoothB (by norm_num : (0:ℝ)<1)
  let d := min v D.radius
  let C := 1024*(T+4)^2
  have hd : 0 < d := lt_min hv D.positive
  have hc : 0 < C := by dsimp [C]; positivity
  refine ⟨min μ (d^2/(2*C)),lt_min hμ (by positivity),?_⟩
  intro ε E x he hE hseed hsmall
  have hlim := hsmall.trans (min_le_left _ _)
  have hec := (le_div_iff₀ (show 0 < 2*C by positivity)).mp
    (hsmall.trans (min_le_right _ _))
  have same (k : ℕ) (hk : (k:ℝ)*ε ≤ T) : rawOrbit D ε x k = mapOrbit F A ε x k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have ht : (k:ℝ)*ε ≤ T := by rw [Nat.cast_succ,add_mul] at hk; linarith
      let p := mapOrbit F A ε x k
      have hh := (H ε E x he hE hseed hlim k ht).2.2.1
      change ε+p.x^2+p.r^2 ≤ C*(ε*(1+E)) at hh
      have hx : |p.x| < d := by
        apply abs_lt_of_sq_lt_sq _ hd.le
        nlinarith only [hh,hec,sq_nonneg p.r,he]
      have hr : |p.r| < d := by
        apply abs_lt_of_sq_lt_sq _ hd.le
        nlinarith only [hh,hec,sq_nonneg p.x,he]
      rw [rawOrbit,mapOrbit,ih ht]
      exact raw_step hA D ε p (hx.trans_le (min_le_right _ _)) (hr.trans_le (min_le_right _ _))
        (V p.x (hx.trans_le (min_le_left _ _))).2
  intro k hk
  refine ⟨same k hk,?_⟩
  rw [same k hk]
  exact (H ε E x he hE hseed hlim k hk).1

theorem extension_tracking : ExtensionStatement := by
  intro A hA D T hT
  obtain ⟨μ,hμ,bound⟩ := extension_transfer A hA D T hT
  exact ⟨μ,hμ,fun ε E x he hE hs hμ' k hk => (bound ε E x he hE hs hμ' k hk).2⟩

/-- Smooth nonzero cubic coefficient off the tube. -/
def outer (r : ℝ) := Real.smoothTransition (r^2-1)

private theorem outer_smooth : ContDiff ℝ ∞ outer :=
  (@Real.smoothTransition.contDiff ⊤).comp (by fun_prop)

private theorem outer_zero {r : ℝ} (hr : |r| < 1/2) : outer r = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith only [mul_self_le_mul_self (abs_nonneg r) hr.le, sq_abs r]

def exampleData (A : ℝ → ℝ) (hA : Good A) : Data A where
  s := sharp A
  φ := fun r _ => outer r
  h := tilt A
  ψ := fun x r _ => x^2+(outer r)^2
  smoothS := by unfold Function.uncurry sharp; have := hA.1; fun_prop
  smoothCubic := by unfold Function.uncurry; exact outer_smooth.comp contDiff_fst
  smoothTilt := by unfold Function.uncurry tilt; have := hA.1; fun_prop
  smoothQuartic := by have := outer_smooth; fun_prop
  b := id
  smoothB := contDiff_id
  radius := 1/2
  positive := by norm_num
  form x r z _ hr := by rw [outer_zero hr]; simp; ring
  tiltForm _ _ _ := rfl

theorem example_nonnegative (A : ℝ → ℝ) (hA : Good A) (x r z : ℝ) :
    0 ≤ rawLoss (exampleData A hA) 0 x r z := by
  have h : 0 ≤ sharp A r z/2 + outer r*x + x^2*(x^2+(outer r)^2) := by
    dsimp [sharp]
    nlinarith only [sq_nonneg (A z*r+1/2),sq_nonneg (outer r*x+1/2),sq_nonneg (x^2)]
  have he := mul_nonneg (sq_nonneg x) h
  dsimp [rawLoss,exampleData]; linarith only [he]

theorem example_nontrivial :
    let A := fun z : ℝ => 1+Real.sin z/4
    let D := exampleData A variable_slope
    A 0 ^ 2 ≠ A (Real.pi/2)^2 ∧ D.φ 2 0 = 1 ∧ D.ψ (1/8) 0 0 = 1/64 ∧
    rawLoss D 0 (1/8) 0 0 - loss A 0 (1/8) 0 0 = (1/8:ℝ)^6 := by
  have ho : outer 2 = 1 := Real.smoothTransition.one_of_one_le (by norm_num : 1 ≤ (2:ℝ)^2-1)
  have hz : outer 0 = 0 := outer_zero (by norm_num)
  norm_num [exampleData,rawLoss,loss,sharp,tilt,ho,hz,Real.sin_pi_div_two]

def firstSliding : Data (fun _ => 1) where
  s := sharp (fun _ => 1)
  φ := fun _ _ => 0
  h := tilt (fun _ => 1)
  ψ := fun _ _ _ => 0
  smoothS := by unfold Function.uncurry sharp; fun_prop
  smoothCubic := contDiff_const
  smoothTilt := by unfold Function.uncurry tilt; fun_prop
  smoothQuartic := contDiff_const
  b := fun _ => 0
  smoothB := contDiff_const
  radius := 1
  positive := by norm_num
  form := by intros; simp
  tiltForm := by intros; rfl

theorem firstSliding_raw (ε x r z : ℝ) : rawLoss firstSliding ε x r z = EoS.Sliding.loss ε x r z := by
  rw [← sliding_loss ε x r z]
  simp [rawLoss,firstSliding,loss]

#print axioms extension_tracking
#print axioms example_nonnegative
#print axioms example_nontrivial
#print axioms firstSliding_raw
end EoS.R3.Extension

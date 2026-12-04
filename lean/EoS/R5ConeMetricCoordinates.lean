module
public import EoS.R5ConeMetricRate
public import EoS.R5ConePairAction

/-! Second-order pair coefficients in the moving metric. The raw momentum is
sharpness displacement divided by δ. Correct its normalization and remove
the normal displacement from the slope and the confinement parameter. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric.Coordinates
open R3.Action R4.Action
open scoped ContDiff Topology

/-- Division by a moving slope with zero fast velocity. -/
private theorem divide {A P : ℝ → ℝ} {a u v j k : ℝ} (ha : a ≠ 0)
    (sA : ContDiffAt ℝ ∞ A 0) (sP : ContDiffAt ℝ ∞ P 0)
    (aj : Jet2 A a 0 j) (pj : Jet2 P (a*u) v k) :
    Jet2 (fun t => P t/A t) u (v/a) ((k-j*u)/a) := by
  have hn : A 0 ≠ 0 := aj.val0 ▸ ha
  let U := fun t => P t/A t
  have du : HasDerivAt U (v/a) 0 := by
    convert pj.first.div aj.first hn using 1
    rw [aj.val0]; field_simp [ha]; ring
  obtain ⟨e,uj⟩ := Jet2.of_smooth (sP.div sA hn) du
  have u0 : U 0=u := by simp [U,aj.val0,pj.val0,ha]
  change Jet2 U (U 0) (v/a) e at uj
  rw [u0] at uj
  have eqn : (fun t => A t*U t) =ᶠ[𝓝 0] P := by
    filter_upwards [aj.first.continuousAt.eventually_ne hn] with t ht
    dsimp [U]; field_simp
  have sec := (aj.mul uj).second
  have eq2 := sec.congr_of_eventuallyEq eqn.deriv.symm
  have val := eq2.unique pj.second
  convert uj using 1
  field_simp [ha]; linarith

/-- Add a second-order increment whose forcing is smooth at the initial
state. Only its zero-radius value enters the second derivative. -/
theorem increment {g v k : ℝ → ℝ} {x dx ddx v₁ : ℝ}
    (jg : Jet2 g x dx ddx) (sv : ContDiffAt ℝ ∞ v 0) (sk : ContDiffAt ℝ ∞ k 0)
    (hv : HasDerivAt v v₁ 0) :
    Jet2 (fun t => g t+t*v t+t^2*k t) x (dx+v 0) (ddx+2*v₁+2*k 0) := by
  obtain ⟨_,jv⟩ := Jet2.of_smooth sv hv
  obtain ⟨_,jk⟩ := Jet2.of_smooth sk (sk.differentiableAt (by simp)).hasDerivAt
  convert (jg.add (Jet2.time.mul jv)).add (Jet2.time.sq.mul jk) using 1 <;> first | rfl | ring

/-- For any smooth raw pair curves with the sharpness and metric Taylor
coefficients, the corrected terminal slope, confinement and momentum have
these jets. The transported Hessian and confinement gradient need only
have zero first derivative over the pair. -/
theorem corrected_raw_jets {A B P N V : ℝ → ℝ} {a b u f Q lam beta adot w : ℝ}
    (ha : 0 < a) (sA : ContDiffAt ℝ ∞ A 0) (sP : ContDiffAt ℝ ∞ P 0)
    (sN : ContDiffAt ℝ ∞ N 0) (sV : ContDiffAt ℝ ∞ V 0)
    (aj : Jet2 A a 0 (4*(adot+a*lam*f))) (bj : Jet2 B b 0 (4*(w+a*beta*f)))
    (pj : Jet2 P (a*u) (2*a^2*f) (-2*a^3*Q*u))
    (n0 : N 0=lam) (v0 : V 0=beta) (n1 : HasDerivAt N 0 0) (v1 : HasDerivAt V 0 0) :
    let U := fun t => P t/A t
    Jet2 (fun t => A t-t*U t*N t) a (-u*lam) (4*adot) ∧
    Jet2 (fun t => B t-t*U t*V t) b (-u*beta) (4*w) ∧
    Jet2 (fun t => U t+t*N t*(U t)^2/(2*A t)) u (2*a*f+lam*u^2/(2*a))
      (-2*a^2*Q*u-4*u*adot/a) := by
  intro U
  have uj := divide ha.ne' sA sP aj pj
  change Jet2 U _ _ _ at uj
  have dn := (uj.first.mul n1).neg
  have dv := (uj.first.mul v1).neg
  have hA : A 0 ≠ 0 := aj.val0 ▸ ha.ne'
  have su : ContDiffAt ℝ ∞ U 0 := sP.div sA hA
  have jA := increment aj (su.mul sN).neg (contDiffAt_const (c:=(0:ℝ))) dn
  have jB := increment bj (su.mul sV).neg (contDiffAt_const (c:=(0:ℝ))) dv
  have vel := (n1.mul (uj.first.pow 2)).div ((aj.first.const_mul 2)) (mul_ne_zero (by norm_num) hA)
  have jU := increment uj ((sN.mul (su.pow 2)).div (contDiffAt_const.mul sA) (mul_ne_zero (by norm_num) hA))
    (contDiffAt_const (c:=(0:ℝ))) vel
  refine ⟨?_,?_,?_⟩
  · convert jA using 1
    · funext t; ring
    · simp [uj.val0,n0]
    · simp [uj.val0,n0]; field_simp [ha.ne']; ring
  · convert jB using 1
    · funext t; ring
    · simp [uj.val0,v0]
    · simp [uj.val0,v0]; field_simp [ha.ne']; ring
  · convert jU using 1
    · funext t; dsimp; ring
    · simp [uj.val0,n0,aj.val0]; field_simp [ha.ne']
    · simp [uj.val0,n0,aj.val0]; field_simp [ha.ne']; ring

#print axioms corrected_raw_jets
end EoS.R5.ConeMetric.Coordinates

module
public import EoS.R5FlatSharpTaylor
public import Mathlib.Analysis.Calculus.Taylor

/- Target: uniform fourth-order control for the critical scalar component.
   Progress: parameter-uniform Taylor expansion with explicit ray jets.
   Next: apply it to the pure critical component and the stable secant. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Critical
open EoS.R4.Action (timeJet timeJet_deriv timeJet_smooth)
open Set
open scoped ContDiff
variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem ray_iterated {f : ℝ × P → ℝ} (hf : ContDiff ℝ ∞ f) (p : P) (n : ℕ) :
    iteratedDeriv n (fun t => f (t,p)) = fun t => timeJet n f (t,p) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext (fun t => (timeJet_deriv isOpen_univ hf.contDiffOn k t p (mem_univ _)).deriv)

/-- Explicit integral-order remainder, uniform in any compact family. -/
theorem compact_taylor {f : ℝ × P → ℝ} (hf : ContDiff ℝ ∞ f) {K : Set P}
    (hk : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t p, 0 ≤ t → t ≤ 1 → p ∈ K →
      |f (t,p) - ∑ j ∈ Finset.range (n+1), (t^j/(j.factorial:ℝ))*
        iteratedDeriv j (fun s => f (s,p)) 0| ≤ C*t^(n+1) := by
  let I := Icc (0:ℝ) 1
  have sm := contDiffOn_univ.mp (timeJet_smooth isOpen_univ hf.contDiffOn (n+1))
  obtain ⟨J,hJ⟩ := (isCompact_Icc.prod hk : IsCompact (I ×ˢ K)).bddAbove_image sm.continuous.abs.continuousOn
  let C := max 1 J
  have hC : 1 ≤ C := le_max_left ..
  refine ⟨C,hC,?_⟩
  intro t p h0 h1 hp
  let g := fun t => f (t,p)
  have gs : ContDiff ℝ ∞ g := hf.comp (contDiff_id.prodMk contDiff_const)
  have eqn (j : ℕ) {u : ℝ} (hu : u ∈ I) :
      iteratedDerivWithin j g I u = iteratedDeriv j g u :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (gs.of_le (by simp)).contDiffAt hu
  have ht := taylor_mean_remainder_bound (n:=n) (f:=g) (a:=0) (b:=1)
    (gs.of_le (by simp)).contDiffOn ⟨h0,h1⟩ (C:=C) (fun u hu => by
      rw [eqn _ hu,ray_iterated hf p,Real.norm_eq_abs]
      exact (hJ (mem_image_of_mem _ (show (u,p) ∈ I ×ˢ K from ⟨hu,hp⟩))).trans (le_max_right ..))
  rw [Real.norm_eq_abs,taylor_within_apply,sub_zero] at ht
  refine Eq.trans_le (congrArg abs (congrArg (g t-·) ?_)) (ht.trans ?_)
  · apply Finset.sum_congr rfl
    intro j _
    rw [eqn j (left_mem_Icc.mpr zero_le_one),smul_eq_mul,div_eq_mul_inv,mul_comm (t^j)]
  · exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos n)

/-- Uniform linearization of a smooth observable along an arbitrary compact
set of base points and test directions. Works even when the direction is
chosen nonsmoothly within that compact set. -/
theorem compact_linear {f : P × X → ℝ} (hf : ContDiff ℝ ∞ f)
    {K : Set ((P × X) × X)} (hk : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t p u d, 0 ≤ t → t ≤ 1 → ((p,u),d) ∈ K →
      |f (p,u+t • d)-f (p,u)-t*fderiv ℝ (fun z => f (p,z)) u d| ≤ C*t^2 := by
  let F (z : ℝ × ((P × X) × X)) := f (z.2.1.1,z.2.1.2+z.1 • z.2.2)
  have sm : ContDiff ℝ ∞ F := hf.comp (by fun_prop)
  obtain ⟨C,hC,est⟩ := compact_taylor sm hk 1
  refine ⟨C,hC,?_⟩
  intro t p u d h0 h1 hmem
  let g (z : X) := f (p,z)
  have gs : ContDiff ℝ ∞ g := hf.comp (contDiff_const.prodMk contDiff_id)
  have path : HasDerivAt (fun s : ℝ => u+s • d) d 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const d).const_add u)
  have grad := (gs.differentiable (by simp) (u+(0:ℝ) • d)).hasFDerivAt.comp_hasDerivAt 0 path
  have jet : iteratedDeriv 1 (fun s => F (s,((p,u),d))) 0 = fderiv ℝ g u d := by
    rw [iteratedDeriv_one]
    simpa [Function.comp_def,F] using grad.deriv
  have H := est t ((p,u),d) h0 h1 hmem
  rw [Finset.sum_range_succ,Finset.sum_range_one,jet] at H
  simpa [F,g,sub_sub] using H

#print axioms compact_taylor
#print axioms compact_linear
end EoS.R5.Cone.Critical

module

public import EoS.R3KrylovStatement
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section
noncomputable section
namespace EoS.R3.Krylov
open Set Filter
open scoped Topology
variable {r : ℕ}

private abbrev Initial (r : ℕ) := Vec r × {m : Mat r // m.IsSymm}

private theorem continuous_W : Continuous (fun p : Initial r => W p.1 p.2.val) := by
  have v (n : ℕ) (i : Fin r) : Continuous (fun p : Initial r => vector p.1 p.2.val n i) := by
    induction n generalizing i with
    | zero => change Continuous (fun p : Initial r => p.1 i); fun_prop
    | succ n ih =>
      change Continuous (fun p : Initial r => ∑ j, p.2.val i j*vector p.1 p.2.val n j)
      apply continuous_finsetSum
      intro j _
      apply Continuous.mul _ (ih j)
      have hproj : Continuous (fun p : Initial r => p.2.val) := continuous_subtypeVal.comp continuous_snd
      exact (continuous_apply_apply i j).comp hproj
  unfold W
  simp only [Matrix.det_apply',frame]
  fun_prop

private theorem analytic_line (a : ℝ → Vec r) (U : ℝ → Mat r) (x : ℝ)
    (ha : ∀ i, AnalyticAt ℝ (fun t => a t i) x)
    (hU : ∀ i j, AnalyticAt ℝ (fun t => U t i j) x) :
    AnalyticAt ℝ (fun t => W (a t) (U t)) x := by
  have v (n : ℕ) (i : Fin r) : AnalyticAt ℝ (fun t => vector (a t) (U t) n i) x := by
    induction n generalizing i with
    | zero => exact ha i
    | succ n ih =>
      change AnalyticAt _ (fun t => ∑ j, U t i j*vector (a t) (U t) n j) _
      exact Finset.analyticAt_fun_sum _ (fun j _ => (hU i j).mul (ih j))
  unfold W
  simp only [Matrix.det_apply',frame]
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _ => v i.val (σ i)))

private def model (r : ℕ) : Initial r :=
  ⟨fun _ => 1,Matrix.diagonal (fun i : Fin r => (i.val:ℝ)), Matrix.isSymm_diagonal _⟩

private theorem model_nonzero : W (model r).1 (model r).2.val ≠ 0 := by
  let d (i : Fin r) : ℝ := i.val
  have H (j : ℕ) (i : Fin r) : vector (model r).1 (model r).2.val j i = (d i)^j := by
    induction j generalizing i with
    | zero => simp [vector,model]
    | succ j ih =>
      change ((Matrix.diagonal d).mulVec (vector _ _ j)) i = _
      rw [Matrix.mulVec_diagonal,ih,pow_succ,mul_comm]
  have frame_eq : frame (model r).1 (model r).2.val = Matrix.vandermonde d := by
    ext i j; exact H j.val i
  rw [W,frame_eq,Matrix.det_vandermonde_ne_zero_iff]
  intro i j h
  change (i.val:ℝ) = j.val at h
  exact Fin.ext (by exact_mod_cast h)

theorem typical : TypicalStatement := by
  intro r
  refine ⟨isOpen_ne.preimage continuous_W,fun p => ?_⟩
  let q := model r
  let a (t : ℝ) : Vec r := p.1+t • (q.1-p.1)
  let U (t : ℝ) := p.2.val+t • (q.2.val-p.2.val)
  let curve (t : ℝ) : Initial r := ⟨a t,U t,p.2.property.add ((q.2.property.sub p.2.property).smul t)⟩
  have hcurve : Continuous curve := by unfold curve a U; fun_prop
  have c0 : curve 0=p := by simp [curve,a,U]
  have hfun : AnalyticOnNhd ℝ (fun t => W (a t) (U t)) univ := by
    intro x _
    apply analytic_line
    · intro i; change AnalyticAt ℝ (fun t => p.1 i+t*(q.1 i-p.1 i)) x; fun_prop
    · intro i j; change AnalyticAt ℝ (fun t => p.2.val i j+t*(q.2.val i j-p.2.val i j)) x; fun_prop
  by_contra hn
  rw [mem_closure_iff_frequently,not_frequently] at hn
  have htend : Tendsto curve (𝓝 0) (𝓝 p) := c0 ▸ hcurve.continuousAt
  have hz : (fun t => W (a t) (U t)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [htend.eventually hn] with t ht
    simpa [curve] using ht
  have eq := congrFun (hfun.eq_of_eventuallyEq analyticOnNhd_const hz) 1
  change W (a 1) (U 1) = 0 at eq
  apply model_nonzero (r:=r)
  simpa [a,U,q] using eq

#print axioms typical
end EoS.R3.Krylov

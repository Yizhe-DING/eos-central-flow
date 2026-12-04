module

public import EoS.R3QuarticStep
public import EoS.R3TaylorTools

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open Set
open scoped ContDiff
open Taylor

private def logDef (ψ : ℝ) (x : Param) :=
  Real.log (1+x.1*x.2 2+(x.1*x.2 2)^2+4*ψ*x.1^2*Real.exp (2*x.2 1)) -
    x.1*x.2 2-x.1^2*((x.2 2)^2/2+4*ψ*Real.exp (2*x.2 1))

private theorem logDen_pos {ψ : ℝ} (hψ : 0 ≤ ψ) (t l u : ℝ) :
    0 < 1+t*u+(t*u)^2+4*ψ*t^2*Real.exp (2*l) := by
  nlinarith only [sq_nonneg (t*u+1/2),mul_nonneg (mul_nonneg hψ (sq_nonneg t)) (Real.exp_pos (2*l)).le]

private theorem logSmooth {ψ : ℝ} (hψ : 0 ≤ ψ) : ContDiffOn ℝ ∞ (logDef ψ) domain := by
  unfold logDef
  fun_prop (disch := intros; exact (logDen_pos hψ _ _ _).ne')

private theorem logFlat {ψ : ℝ} (hψ : 0 ≤ ψ) (p : Tests) (hp : 0 < p 0) :
    ∀ j < 3, jet j (logDef ψ) (0,p)=0 := by
  let u := p 2
  let B := u^2+4*ψ*Real.exp (2*p 1)
  let J := B-u^2/2
  let den (s : ℝ) := 1+s*u+s^2*B
  let top (s : ℝ) := u+2*s*B
  let prime (s : ℝ) := top s/den s-u-2*s*J
  have denpos (s : ℝ) : 0 < den s := by
    convert logDen_pos hψ s (p 1) u using 1
    dsimp [den,B]; ring
  have dDen (s : ℝ) : HasDerivAt den (top s) s := by
    convert ((((hasDerivAt_id s).mul_const u).const_add 1).add (((hasDerivAt_id s).pow 2).mul_const B)) using 1
    · rfl
    · simp [top]
  have first (s : ℝ) : HasDerivAt (fun r => logDef ψ (r,p)) (prime s) s := by
    have d := (((dDen s).log (denpos s).ne').sub ((hasDerivAt_id s).mul_const u)).sub
      (((hasDerivAt_id s).pow 2).mul_const J)
    convert d using 1
    · funext r
      dsimp [logDef,den,B,J,u]
      ring_nf
    · simp [prime]
  have near (s : ℝ) (hs : (s,p) ∈ domain) := (jet_deriv (logSmooth hψ) 0 s p hs).unique (first s)
  have hs : (0,p) ∈ domain := by exact ⟨hp,by simpa [path] using hp⟩
  intro j hj
  interval_cases j
  · simp [jet,logDef]
  · rw [near 0 hs]; simp [prime,top,den]
  · have eq : (fun s => jet 1 (logDef ψ) (s,p)) =ᶠ[nhds 0] prime := by
      have op : IsOpen {s : ℝ | (s,p) ∈ domain} := domain_open.preimage (continuous_id.prodMk continuous_const)
      filter_upwards [op.mem_nhds hs] with s h using near s h
    have topD := (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const B).const_add u
    have dd := (((topD.div (dDen 0) (denpos 0).ne').sub_const u)).sub
      (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const J)
    have res := ((jet_deriv (logSmooth hψ) 1 0 p hs).congr_of_eventuallyEq eq.symm).unique dd
    rw [res]; dsimp [top,den,J,B]; ring

theorem quartic_log_jet (ψ : ℝ) (hψ : 0 ≤ ψ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ l u t : ℝ, |l| ≤ B → |u| ≤ B → 0 < t → t ≤ 1/L →
      ∃ j, quarticFastL ψ t l u = l+t*u+t^2*j ∧ |j-(u^2/2+4*ψ*Real.exp (2*l))| ≤ L*t := by
  obtain ⟨L,hL,bd⟩ := flat_bound (logSmooth hψ) 3 B hB (logFlat hψ)
  refine ⟨L,hL,?_⟩
  intro l u t hl hu ht htL
  let p : Tests := ![1,l,u,0,0,0,0]
  have hp (i : Fin 7) : |p i| ≤ B := by fin_cases i <;> simp [p] <;> linarith
  have bound := bd t p ht htL (by norm_num [p]) hp
  let j := (quarticFastL ψ t l u-l-t*u)/t^2
  refine ⟨j,by dsimp [j]; field_simp; ring,?_⟩
  have eq : j-(u^2/2+4*ψ*Real.exp (2*l)) = logDef ψ (t,p)/t^2 := by
    change (l+Real.log _-l-t*u)/t^2-_= (Real.log _-t*u-t^2*(u^2/2+4*ψ*Real.exp (2*l)))/t^2
    dsimp [p]; field_simp; ring
  rw [eq,abs_div,abs_of_nonneg (sq_nonneg t),div_le_iff₀ (sq_pos_of_pos ht)]
  nlinarith only [bound]

end EoS.R3.Action

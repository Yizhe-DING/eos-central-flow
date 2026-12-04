module

public import EoS.R4ActionPair

@[expose] public section
noncomputable section
namespace EoS.R4.Action

open EoS.R3.Action Set Filter
open scoped ContDiff Topology

theorem frame_in (p : Phase) : frame p ∈ positiveCylinder := by change (0:ℝ)<1; norm_num
theorem exp_log_sq {a : ℝ} (ha : a ≠ 0) : Real.exp (2*Real.log a) = a^2 := by
  rw [←Real.log_abs a,two_mul,Real.exp_add,Real.exp_log (abs_pos.mpr ha),←sq,sq_abs]

private theorem area_jet {l u : ℝ → ℝ} {a b d v j w : ℝ}
    (L : Jet2 l a d j) (U : Jet2 u b v w) (tangent : -drive 1 a*d+b*v=0) :
    Jet2 (fun t => phaseArea (1,l t,u t)) (phaseArea (1,a,b)) 0
      (Hphase (1,a,b)*(Real.exp (2*a)*d^2-drive 1 a*j+v^2+b*w)) := by
  obtain ⟨sF,sH,_,_,diff⟩ := physical_differentials
  let P (t : ℝ) : CircleState := (1,l t,u t)
  have inz (t : ℝ) : P t ∈ positiveCylinder := by change (0:ℝ)<1; norm_num
  have P₀ : P 0=(1,a,b) := by simp [P,L.val0,U.val0]
  have dp {r : ℝ} {d' v' : ℝ} (hl : HasDerivAt l d' r) (hu : HasDerivAt u v' r) :
      HasDerivAt P (0,d',v') r := (hasDerivAt_const _ _).prodMk (hl.prodMk hu)
  have D {r : ℝ} {d' v' : ℝ} (hl : HasDerivAt l d' r) (hu : HasDerivAt u v' r) :
      HasDerivAt (fun t => phaseArea (P t)) (Hphase (P r)*(-drive 1 (l r)*d'+u r*v')) r := by
    have hh := ((sF.contDiffAt (cylinder_open.mem_nhds (inz r))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r (dp hl hu)
    rw [(diff _ (inz r)).1] at hh
    simpa [P,Function.comp_def] using! hh
  have nearD : ∀ᶠ r in 𝓝 0, deriv (fun t => phaseArea (P t)) r =
      Hphase (P r)*(-drive 1 (l r)*deriv l r+u r*deriv u r) := by
    filter_upwards [L.near0,U.near0] with r hl hu using (D hl.hasDerivAt hu.hasDerivAt).deriv
  have DH := ((sH.contDiffAt (cylinder_open.mem_nhds (inz 0))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (dp L.first U.first)
  have f' := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (((L.first.const_mul 2).exp).div_const 2)
  have rate' := ((f'.neg.mul L.second).add (U.first.mul U.second))
  have snd := DH.mul rate'
  refine ⟨by rw [L.val0,U.val0],?_,?_,?_⟩
  · filter_upwards [L.near0,U.near0] with r hl hu using (D hl.hasDerivAt hu.hasDerivAt).differentiableAt
  · simpa only [P₀,L.val0,U.val0,tangent,mul_zero] using D L.first U.first
  · apply HasDerivAt.congr_of_eventuallyEq _ nearD
    convert snd using 1 <;> try rfl
    dsimp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Function.comp_apply,Pi.div_apply,Function.comp_def] at *
    rw [P₀,L.first.deriv,U.first.deriv,L.val0,U.val0]
    change _ = _*(-drive 1 a*d+b*v) + _
    rw [tangent,mul_zero,zero_add]
    unfold drive
    ring

def correction (R : CircleState → ℝ) (C : ℝ) (p : Phase) :=
  R (frame p) - Hphase (frame p)*force p.1*C*p.1/2

def normalizedRate (lam h C D : ℝ) := 2-lam+4*(D-C^2)-h

theorem pair_area_jet (lam h C D : ℝ) (p : Phase) (hn : p.1 ≠ 0) :
    Jet2 (fun t => oscArea (pair lam h C D t p)) (oscArea p) 0
      (Hphase (frame p)*(4*p.1^2*p.2^2 - 2*force p.1*pairJL lam C D p.1 p.2
        +4*(force p.1)^2+2*p.2*pairJU lam h C p.1 p.2)) := by
  have f : drive 1 (Real.log p.1) = force p.1 := by rw [drive,exp_log_sq hn,force]
  obtain ⟨hl,hu⟩ := pair_jets lam h C D p hn
  have t := area_jet hl hu (by rw [f]; ring)
  convert t using 1 <;> try rfl
  rw [exp_log_sq hn,f]
  dsimp only [frame]
  ring

end EoS.R4.Action

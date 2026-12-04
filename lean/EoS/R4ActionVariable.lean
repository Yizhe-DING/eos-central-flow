module

public import EoS.R4ActionAreaJets

@[expose] public section
noncomputable section
namespace EoS.R4.Action

open EoS.R3.Action Set Filter
open scoped ContDiff Topology

/-- Composition with a zero-velocity slow parameter. -/
theorem Jet2.stationary {g f : ℝ → ℝ} {a e : ℝ} (h : Jet2 f a 0 e)
    (hg : ContDiff ℝ ∞ g) : Jet2 (fun t => g (f t)) (g a) 0 (deriv g a*e) := by
  have gd := hg.differentiable (by simp)
  have f1 := (gd (f 0)).hasDerivAt.comp 0 h.first
  have g' := ((hg.deriv' (n:=∞)).differentiable (by simp) (f 0)).hasDerivAt.comp 0 h.first
  have d2 := g'.mul h.second
  have nearD : deriv (fun t => g (f t)) =ᶠ[𝓝 0] (deriv g ∘ f)*deriv f := by
    filter_upwards [h.near0] with t ft using ((gd (f t)).hasDerivAt.comp t ft.hasDerivAt).deriv
  refine ⟨by rw [h.val0],h.near0.mono (fun t ft => (gd (f t)).comp t ft),by simpa [Function.comp_def] using! f1,?_⟩
  apply HasDerivAt.congr_of_eventuallyEq _ nearD
  convert d2 using 1
  simp [h.first.deriv,h.val0]

/-- Pull back the oscillator area along a general jet with stationary β at
first order. The β-acceleration enters through the parameter differential. -/
theorem variable_area_jet {B l u : ℝ → ℝ} {b b₂ a p d v j w : ℝ}
    (βj : Jet2 B b 0 b₂) (hb : 0 < b) (L : Jet2 l a d j) (U : Jet2 u p v w)
    (tangent : -drive b a*d+p*v=0) :
    Jet2 (fun t => phaseArea (B t,l t,u t)) (phaseArea (b,a,p)) 0
      (Pphase (b,a,p)*b₂+Hphase (b,a,p)*(Real.exp (2*a)*d^2-drive b a*j+v^2+p*w)) := by
  obtain ⟨sF,sH,sPar,_,diff⟩ := physical_differentials
  let W (t : ℝ) : CircleState := (B t,l t,u t)
  have W₀ : W 0=(b,a,p) := by simp [W,βj.val0,L.val0,U.val0]
  have ok : ∀ᶠ t in 𝓝 0, W t ∈ positiveCylinder :=
    βj.first.continuousAt.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds (βj.val0 ▸ hb))
  have in0 : W 0 ∈ positiveCylinder := by change 0<B 0; rwa [βj.val0]
  have dp {r d' v' B' : ℝ} (b' : HasDerivAt B B' r) (hl : HasDerivAt l d' r) (hu : HasDerivAt u v' r) :
      HasDerivAt W (B',d',v') r := b'.prodMk (hl.prodMk hu)
  have derW {r d' v' B' : ℝ} (hr : W r ∈ positiveCylinder) (b' : HasDerivAt B B' r)
      (hl : HasDerivAt l d' r) (hu : HasDerivAt u v' r) :
      HasDerivAt (fun t => phaseArea (W t))
      (Pphase (W r)*B'+Hphase (W r)*(-drive (B r) (l r)*d'+u r*v')) r := by
    have hh := ((sF.contDiffAt (cylinder_open.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r (dp b' hl hu)
    rw [(diff _ hr).1] at hh
    simpa [W,Function.comp_def] using! hh
  have nearD : ∀ᶠ r in 𝓝 0, deriv (fun t => phaseArea (W t)) r =
      Pphase (W r)*deriv B r+Hphase (W r)*(-drive (B r) (l r)*deriv l r+u r*deriv u r) := by
    filter_upwards [ok,βj.near0,L.near0,U.near0] with r hr b' hl hu using
      (derW hr b'.hasDerivAt hl.hasDerivAt hu.hasDerivAt).deriv
  have veld := dp βj.first L.first U.first
  have DH := ((sH.contDiffAt (cylinder_open.mem_nhds in0)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 veld
  have Dβ := ((sPar.contDiffAt (cylinder_open.mem_nhds in0)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 veld
  have f' := βj.first.sub (((L.first.const_mul 2).exp).div_const 2)
  have snd := (Dβ.mul βj.second).add (DH.mul ((f'.neg.mul L.second).add (U.first.mul U.second)))
  refine ⟨by rw [βj.val0,L.val0,U.val0],?_,?_,?_⟩
  · filter_upwards [ok,βj.near0,L.near0,U.near0] with r hr b' hl hu using
      (derW hr b'.hasDerivAt hl.hasDerivAt hu.hasDerivAt).differentiableAt
  · simpa only [W₀,βj.val0,L.val0,U.val0,tangent,mul_zero,add_zero] using derW in0 βj.first L.first U.first
  · apply HasDerivAt.congr_of_eventuallyEq _ nearD
    convert snd using 1 <;> try rfl
    dsimp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Function.comp_apply,Pi.div_apply] at *
    rw [W₀,βj.first.deriv,L.first.deriv,U.first.deriv,βj.val0,L.val0,U.val0]
    change _ = _*0+_+(_*(-drive b a*d+p*v) + _)
    rw [tangent,mul_zero,zero_add,mul_zero,zero_add]
    unfold drive
    ring

end EoS.R4.Action

module

public import EoS.R4CycleScaled

@[expose] public section
noncomputable section
namespace EoS.R4.Capture
open Filter Topology
open scoped ContDiff
open Branch

/-- A smooth fixed point in the fully scaled coordinates has the physical
two-cycle and determinant signs of the return map. -/
theorem matching_spectrum (D : Data) (hd : OneDim D) (hh : normalH D 0<0)
    (C : ℝ → Plane) (cs : ContDiffAt ℝ ∞ C 0) (co : C 0=centre D)
    (fixed : ∀ᶠ t in 𝓝 (0:ℝ), two D (t,C t)=C t) :
    ∀ᶠ t in punct,
      let T := planar D (t^2)
      let p := scale t (C t)
      T p≠p ∧ T (T p)=p ∧
        (let J := fderiv ℝ (T ∘ T) p
         let a := (J (1,0)).1
         let b := (J (0,1)).1
         let c := (J (1,0)).2
         let d := (J (0,1)).2
         (a+d)^2<4*(a*d-b*c) ∧ (kappa D 0<0 → a*d-b*c<1) ∧
           (0<kappa D 0 → 1<a*d-b*c)) := by
  let P (t : ℝ) : Plane := ((C t).1,t*(C t).2)
  have ps : ContDiffAt ℝ ∞ P 0 := cs.fst.prodMk (contDiffAt_id.mul cs.snd)
  have po : P 0=(root D,0) := by simp [P,co,centre]
  have coord (t : ℝ) : pt t (P t)=scale t (C t) := rfl
  have residual0 : residual D (0,P 0)=0 := by
    obtain ⟨Q,_,qo,eqn⟩ := smooth_root D hh
    simpa [po,qo] using mem_of_mem_nhds eqn
  have eqn : ∀ᶠ t in 𝓝 (0:ℝ), residual D (t,P t)=0 := by
    filter_upwards [fixed] with t fix
    by_cases ht : t=0
    · simpa [ht] using residual0
    have ret := scaled_return D t (P t)
    rw [coord,Function.comp_apply,two_gd D hd,fix,← coord] at ret
    have x := congrArg Prod.fst ret
    have r := congrArg Prod.snd ret
    change t*(P t).1=t*((P t).1+(residual D (t,P t)).1) at x
    change (P t).2=(P t).2+t^2*(residual D (t,P t)).2 at r
    have h := mul_left_cancel₀ ht x
    have g : t^2*(residual D (t,P t)).2=0 := by linarith only [r]
    exact Prod.ext (by change (residual D (t,P t)).1=0; linarith only [h])
      ((mul_eq_zero.mp g).resolve_left (pow_ne_zero _ ht))
  have hs := asymptotic_sign hd hh ps po eqn
  have cont := ((one_smooth D).continuous.continuousAt.comp (continuousAt_id.prodMk cs.continuousAt)).fst.sub cs.continuousAt.fst
  have sep := cont.eventually_ne (show (one D (0,C 0)).1-(C 0).1≠0 by
    rw [one_zero,co]; change -root D-root D≠0; linarith only [root_pos D hh])
  filter_upwards [self_mem_nhdsWithin,(fixed.and sep).filter_mono nhdsWithin_le_nhds,hs] with t ht he spec
  have nonzero : t≠0 := ht
  refine ⟨?_,(two_gd D hd t (C t)).trans (congrArg (scale t) he.1),?_⟩
  · intro equality
    rw [one_gd] at equality
    have x := congrArg Prod.fst equality
    change t*(one D (t,C t)).1=t*(C t).1 at x
    exact he.2 (sub_eq_zero.mpr (mul_left_cancel₀ nonzero x))
  · simpa only [coord] using spec

end EoS.R4.Capture

module

public import EoS.R5AnisotropicStatement
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.Field.Periodic

public section
noncomputable section

namespace EoS.R5.Anisotropic

open EoS.TwoModeData (Normal Sym frob)
open Set Filter

private def unitV (t : ℝ) : Normal := (Real.cos t, Real.sin t)
private def proj (t : ℝ) : Sym := outer (unitV t)
private def tangent (t : ℝ) : Sym :=
  let x := Real.cos t
  let y := Real.sin t
  (-2*x*y,x*x-y*y,2*x*y)

private theorem unit_norm (t : ℝ) : (Real.cos t)^2+(Real.sin t)^2=1 := by
  linarith only [Real.sin_sq_add_cos_sq t]

private theorem unit_ne (t : ℝ) : unitV t ≠ 0 := by
  intro h
  have hx : Real.cos t = 0 := congrArg Prod.fst h
  have hy : Real.sin t = 0 := congrArg Prod.snd h
  have hu := unit_norm t
  simp [hx,hy] at hu

private theorem proj_ne (t : ℝ) : proj t ≠ 0 := by
  intro h
  have hx : Real.cos t * Real.cos t = 0 := congrArg Prod.fst h
  have hy : Real.sin t * Real.sin t = 0 := congrArg (fun A : Sym => A.2.2) h
  nlinarith only [unit_norm t,hx,hy]

private theorem proj_deriv (t : ℝ) : HasDerivAt proj (tangent t) t := by
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  have der := HasDerivAt.prodMk (hc.mul hc) (HasDerivAt.prodMk (hc.mul hs) (hs.mul hs))
  convert der using 1
  · rfl
  · ext <;> dsimp [tangent] <;> ring

private theorem frob_deriv {f g : ℝ → Sym} {df dg : Sym} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun z => frob (f z) (g z)) (frob df (g t)+frob (f t) dg) t := by
  let P := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Q := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let R := ContinuousLinearMap.fst ℝ ℝ ℝ
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  have f1 := P.hasFDerivAt.comp_hasDerivAt t hf
  have g1 := P.hasFDerivAt.comp_hasDerivAt t hg
  have f2 := R.hasFDerivAt.comp_hasDerivAt t (Q.hasFDerivAt.comp_hasDerivAt t hf)
  have g2 := R.hasFDerivAt.comp_hasDerivAt t (Q.hasFDerivAt.comp_hasDerivAt t hg)
  have f3 := S.hasFDerivAt.comp_hasDerivAt t (Q.hasFDerivAt.comp_hasDerivAt t hf)
  have g3 := S.hasFDerivAt.comp_hasDerivAt t (Q.hasFDerivAt.comp_hasDerivAt t hg)
  convert ((f1.mul g1).add ((f2.const_mul 2).mul g2)).add (f3.mul g3) using 1
  · rfl
  · dsimp [frob,P,Q,R,S]
    ring

private def b (K : Op) (S : Sym) (t : ℝ) := frob (K S) (proj t)
private def q (K : Op) (t : ℝ) := frob (proj t) (K (proj t))
private def ratio (K : Op) (S : Sym) (t : ℝ) := b K S t ^ 2 / q K t
private def weight (K : Op) (S : Sym) (t : ℝ) := b K S t / q K t
private def seed (K : Op) (S : Sym) (t : ℝ) : Normal := Real.sqrt (weight K S t) • unitV t

private theorem bpos {K : Op} {S : Sym} (h : Admissible K S) (t : ℝ) : 0 < b K S t :=
  h.2.2.2 _ (unit_ne t)

private theorem qpos {K : Op} {S : Sym} (h : Admissible K S) (t : ℝ) : 0 < q K t :=
  h.2.1 _ (proj_ne t)

private theorem outer_seed {K : Op} {S : Sym} (h : Admissible K S) (t : ℝ) :
    outer (seed K S t) = weight K S t • proj t := by
  have e := Real.sq_sqrt (div_pos (bpos h t) (qpos h t)).le
  change Real.sqrt (weight K S t)^2 = weight K S t at e
  ext <;> dsimp [outer, seed, proj, unitV]
  · linear_combination (Real.cos t*Real.cos t)*e
  · linear_combination (Real.cos t*Real.sin t)*e
  · linear_combination (Real.sin t*Real.sin t)*e

private theorem frob_swap (A B : Sym) : frob A B = frob B A := by
  unfold frob; ring

private theorem rderiv {K : Op} {S : Sym} (h : Admissible K S) (t : ℝ) :
    let B := b K S t
    let Q := q K t
    let dB := frob (K S) (tangent t)
    let T := frob (K (proj t)) (tangent t)
    HasDerivAt (ratio K S) ((2*B*dB*Q - B^2*(2*T))/Q^2) t := by
  dsimp only
  have dp := proj_deriv t
  have dk := K.hasFDerivAt.comp_hasDerivAt t dp
  have db : HasDerivAt (b K S) (frob (K S) (tangent t)) t := by
    change HasDerivAt (fun z => frob (K S) (proj z)) _ t
    simpa [frob] using frob_deriv (hasDerivAt_const t (K S)) dp
  have dq : HasDerivAt (q K) (2*frob (K (proj t)) (tangent t)) t := by
    convert frob_deriv dp dk using 1
    · rfl
    change 2*frob (K (proj t)) (tangent t) =
       frob (tangent t) (K (proj t))+frob (proj t) (K (tangent t))
    rw [h.1 (proj t) (tangent t),frob_swap (tangent t) (K (proj t))]
    ring
  convert (db.pow 2).div dq (qpos h t).ne' using 1
  · rfl
  · norm_num

private theorem evaluate_seed {K : Op} {S : Sym} (h : Admissible K S) (t : ℝ) :
    frob (K S) (outer (seed K S t)) = ratio K S t := by
  rw [outer_seed h t]
  have hw (c : ℝ) (A B : Sym) : frob A (c • B) = c*frob A B := by
    dsimp [frob]; ring
  rw [hw]
  change b K S t / q K t * b K S t = b K S t ^ 2 / q K t
  ring

private theorem extrema_balance {K : Op} {S : Sym} (h : Admissible K S) {t : ℝ}
    (extr : IsLocalExtr (ratio K S) t) : balanced K S (seed K S t) := by
  have b0 := bpos h t
  have q0 := qpos h t
  have crit := extr.hasDerivAt_eq_zero (rderiv h t)
  have num := (div_eq_zero_iff.mp crit).resolve_right (pow_ne_zero _ q0.ne')
  have slope : frob (K S) (tangent t)*q K t = b K S t*frob (K (proj t)) (tangent t) := by
    apply (mul_left_cancel₀ (a := 2*b K S t) (by positivity))
    nlinarith only [num]
  let M := K (S-outer (seed K S t))
  have matrix : M = K S - weight K S t • K (proj t) := by
    dsimp [M]
    rw [outer_seed h t,map_sub,map_smul]
  have sub_pair (A B C : Sym) (r : ℝ) :
      frob (A-r • B) C = frob A C-r*frob B C := by dsimp [frob]; ring
  have radial : frob M (proj t) = 0 := by
    rw [matrix,sub_pair,frob_swap (K (proj t)) (proj t)]
    change b K S t - (b K S t/q K t)*q K t = 0
    field_simp
    ring
  have orth : frob M (tangent t) = 0 := by
    rw [matrix,sub_pair]
    dsimp only [weight]
    field_simp [q0.ne']
    linarith only [slope]
  let x := Real.cos t
  let y := Real.sin t
  let u := M.1*x+M.2.1*y
  let v := M.2.1*x+M.2.2*y
  have nrm : x^2+y^2=1 := unit_norm t
  have hr : x*u+y*v=0 := by
    dsimp [x,y,u,v]
    dsimp [frob,proj,outer,unitV] at radial
    linarith only [radial]
  have ht : -y*u+x*v=0 := by
    dsimp [x,y,u,v]
    dsimp [frob,tangent] at orth
    linarith only [orth]
  have hu : u=0 := by linear_combination x*hr-y*ht-u*nrm
  have hv : v=0 := by linear_combination y*hr+x*ht-v*nrm
  have wpos : 0 < weight K S t := div_pos b0 q0
  refine ⟨smul_ne_zero (Real.sqrt_pos.mpr wpos).ne' (unit_ne t), ?_⟩
  change action M (Real.sqrt (weight K S t) • (x,y)) = 0
  ext <;> dsimp [action]
  · dsimp [u] at hu
    linear_combination Real.sqrt (weight K S t)*hu
  · dsimp [v] at hv
    linear_combination Real.sqrt (weight K S t)*hv

theorem balanced_pair : BalancedPairStatement := by
  intro K S h
  let f := ratio K S
  let p := 2*Real.pi
  have per : Function.Periodic f p := by
    intro t
    simp [f,p,ratio,b,q,proj,unitV,Real.cos_periodic t,Real.sin_periodic t]
  have hp : 0<p := by dsimp [p]; positivity
  have cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (rderiv h t).continuousAt
  have nonempty : (Icc 0 p).Nonempty := ⟨0,left_mem_Icc.mpr hp.le⟩
  obtain ⟨l,_,hl⟩ := isCompact_Icc.exists_isMinOn nonempty cont.continuousOn
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn nonempty cont.continuousOn
  have lo (t : ℝ) : f l ≤ f t := by
    obtain ⟨y,hy,eq⟩ := per.exists_mem_Ico₀ hp t
    rw [eq]
    exact hl (show y ∈ Icc 0 p from ⟨hy.1,hy.2.le⟩)
  have hi (t : ℝ) : f t ≤ f r := by
    obtain ⟨y,hy,eq⟩ := per.exists_mem_Ico₀ hp t
    rw [eq]
    exact hr (show y ∈ Icc 0 p from ⟨hy.1,hy.2.le⟩)
  by_cases same : f l = f r
  · have isextr (t : ℝ) : IsLocalExtr f t := by
      left
      filter_upwards with z
      exact (hi t).trans ((le_of_eq same.symm).trans (lo z))
    refine ⟨seed K S 0,seed K S (Real.pi/2),extrema_balance h (isextr _),
      extrema_balance h (isextr _),?_⟩
    rw [outer_seed h 0,outer_seed h (Real.pi/2)]
    intro eq
    have e := congrArg (fun A : Sym => A.1) eq
    have pos : 0 < weight K S 0 := div_pos (bpos h 0) (qpos h 0)
    simp [proj,outer,unitV] at e
    linarith
  · have low : IsLocalExtr f l := Or.inl (Filter.Eventually.of_forall lo)
    have high : IsLocalExtr f r := Or.inr (Filter.Eventually.of_forall hi)
    refine ⟨seed K S l,seed K S r,extrema_balance h low,extrema_balance h high,?_⟩
    intro eq
    exact same (by simpa only [evaluate_seed h] using congrArg (frob (K S)) eq)

example : type_of% balanced_pair = BalancedPairStatement := rfl
#print axioms balanced_pair

end EoS.R5.Anisotropic

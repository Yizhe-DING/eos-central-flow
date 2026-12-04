module

public import EoS.R4RawStatement
public import EoS.R4ScaledCalculus

@[expose] public section
noncomputable section
namespace EoS.R4

open Action (Jet2)
open Filter Topology
open scoped ContDiff

private theorem directional {F : Plane → ℝ} {r z : ℝ → ℝ} {t v w : ℝ}
    (hF : ContDiff ℝ ∞ F) (hr : HasDerivAt r v t) (hz : HasDerivAt z w t) :
    HasDerivAt (fun s => F (r s,z s)) (pr F (r t,z t)*v+pz F (r t,z t)*w) t := by
  have H := ((hF.differentiable (by simp) (r t,z t)).hasFDerivAt).comp_hasDerivAt t (hr.prodMk hz)
  have dir : (v,w) = v • ((1,0):Plane) + w • ((0,1):Plane) := by ext <;> simp
  rw [dir,map_add,map_smul,map_smul] at H
  simpa only [smul_eq_mul,pr,pz,Function.comp_def,mul_comm] using H

/-- Chain rule along a curve whose tangential velocity vanishes at the section. -/
private theorem pull {F : Plane → ℝ} {r z : ℝ → ℝ} {r₀ z₀ v j k : ℝ}
    (hF : ContDiff ℝ ∞ F) (R : Jet2 r r₀ v j) (Z : Jet2 z z₀ 0 k) :
    Jet2 (fun t => F (r t,z t)) (F (r₀,z₀)) (pr F (r₀,z₀)*v)
      (pr (pr F) (r₀,z₀)*v^2+pr F (r₀,z₀)*j+pz F (r₀,z₀)*k) := by
  have dr := directional (pr_smooth hF) R.first Z.first
  have dz := directional (pz_smooth hF) R.first Z.first
  have snd := (dr.mul R.second).add (dz.mul Z.second)
  have near : ∀ᶠ t in 𝓝 0, deriv (fun s => F (r s,z s)) t =
      pr F (r t,z t)*deriv r t+pz F (r t,z t)*deriv z t := by
    filter_upwards [R.near0,Z.near0] with t hr hz using (directional hF hr.hasDerivAt hz.hasDerivAt).deriv
  refine ⟨by rw [R.val0,Z.val0],?_,?_,?_⟩
  · filter_upwards [R.near0,Z.near0] with t hr hz using (directional hF hr.hasDerivAt hz.hasDerivAt).differentiableAt
  · simpa only [R.val0,Z.val0,mul_zero,add_zero] using directional hF R.first Z.first
  · apply HasDerivAt.congr_of_eventuallyEq _ near
    convert snd using 1
    rw [R.first.deriv,Z.first.deriv,R.val0,Z.val0]
    ring

private theorem unknown {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ∃ d e, Jet2 f (f 0) d e :=
  ⟨_,Jet2.of_smooth hf.contDiffAt (hf.differentiable (by simp) 0).hasDerivAt⟩

private theorem t3 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : Jet2 (fun t => t^3*f t) 0 0 0 := by
  obtain ⟨_,_,j⟩ := unknown hf
  have h := ((Jet2.time.sq.mul Jet2.time).mul j)
  convert h using 1 <;> first | funext t; dsimp only [id_eq]; ring | norm_num

private def xTail (D : Data) (t : ℝ) (p : Phase) :=
  let v : ℝ × Plane := (t*p.2.1,t*p.2.2,p.1)
  5*D.B v*p.2.1^4 + t*(fderiv ℝ D.B v (1,0,0))*p.2.1^5
private def rTail (D : Data) (t : ℝ) (p : Phase) :=
  let y : Plane := (t*p.2.2,p.1)
  pr D.ψ y*p.2.1^4+t*(fderiv ℝ D.B (t*p.2.1,y) (0,1,0))*p.2.1^5
private def zDrive (D : Data) (t : ℝ) (p : Phase) :=
  let y : Plane := (t*p.2.2,p.1)
  pz D.h y + pz D.s y*p.2.1^2/2+t*pz D.φ y*p.2.1^3+
  t^2*pz D.ψ y*p.2.1^4+t^3*(fderiv ℝ D.B (t*p.2.1,y) (0,0,1))*p.2.1^5

private theorem tails (D : Data) (p : ℝ → Phase) (sm : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (fun t => xTail D t (p t)) ∧ ContDiff ℝ ∞ (fun t => rTail D t (p t)) ∧
    ContDiff ℝ ∞ (fun t => zDrive D t (p t)) := by
  have ps := pr_smooth D.smoothPsi
  have ph := pz_smooth D.smoothH
  have ss := pz_smooth D.smoothS
  have qs := pz_smooth D.smoothPhi
  have vs := pz_smooth D.smoothPsi
  have bs := D.smoothB
  have db := D.smoothB.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  unfold xTail rTail zDrive
  dsimp only
  constructor
  · fun_prop
  constructor <;> fun_prop

/-- A single signed step along a varying input curve. Keeping the input
derivatives explicit lets us evaluate exactly the second step of the pair. -/
private theorem one (D : Data) (p : ℝ → Phase) (sm : ContDiff ℝ ∞ p)
    (z x u x₁ u₁ z₂ x₂ u₂ : ℝ)
    (Z : Jet2 (fun t => (p t).1) z 0 z₂)
    (X : Jet2 (fun t => (p t).2.1) x x₁ x₂)
    (U : Jet2 (fun t => (p t).2.2) u u₁ u₂) :
    let a := slope D z
    let B := -normalH D z
    let lam := rr D.s z
    let h := rr D.h z
    let C := 3*D.φ (0,z)
    let C' := 3*pr D.φ (0,z)
    let D4 := 4*D.ψ (0,z)
    let P (t : ℝ) := scaledStep D t (p t)
    Jet2 (fun t => (P t).1) z 0 (z₂+2*speed D z) ∧
    Jet2 (fun t => (P t).2.1) (-x) (-x₁-a*u*x-C*x^2)
      (-x₂-2*a*u*x₁-(lam*u^2+2*a*u₁)*x-2*C'*u*x^2-4*C*x*x₁-2*D4*x^3) ∧
    Jet2 (fun t => (P t).2.2) u (u₁+B-a*x^2/2)
      (u₂-2*(h*u+lam*u*x^2/2+a*x*x₁+pr D.φ (0,z)*x^3)) := by
  let T := Jet2.time
  have R : Jet2 (fun t => t*(p t).2.2) 0 u (2*u₁) := by
    convert T.mul U using 1 <;> first | rfl | ring
  have sj := pull D.smoothS R Z
  rw [D.sheet,←slope_pr,←rr_pr D.smoothS,s_pz_zero] at sj
  have fj := pull D.smoothPhi R Z
  have pj := pull D.smoothPsi R Z
  have hr := pull (pr_smooth D.smoothH) R Z
  have sr := pull (pr_smooth D.smoothS) R Z
  have fr := pull (pr_smooth D.smoothPhi) R Z
  rw [←h_pr,←rr_pr D.smoothH] at hr
  rw [←slope_pr,←rr_pr D.smoothS] at sr
  obtain ⟨xt,rt,zt⟩ := tails D p sm
  obtain ⟨_,_,zj⟩ := unknown zt
  have gz : zDrive D 0 (p 0) = -speed D z := by
    simp [zDrive,Z.val0,s_pz_zero,speed_pz]
  rw [gz] at zj
  have S := Z.sub (T.sq.mul zj)
  have X3 := X.sq.mul X
  have Xn := (((((Jet2.const 1).sub sj).mul X).sub
    (((((Jet2.const 3).mul T).mul fj).mul X.sq))).sub
    ((((Jet2.const 4).mul T.sq).mul pj).mul X3)) |>.sub (t3 xt)
  have G := (hr.add (((sr.mul X.sq).mul (Jet2.const (1/2:ℝ))))).add ((T.mul fr).mul X3)
  have Un := (U.sub (T.mul G)).sub (t3 rt)
  refine ⟨?_,?_,?_⟩
  · convert S using 1 <;> first | rfl | ring
  · convert Xn using 1
    · funext t
      dsimp only [scaledStep,xTail,id_eq]
      ring
    all_goals ring
  · convert Un using 1
    · funext t
      dsimp only [scaledStep,rTail,id_eq]
      ring
    all_goals ring

theorem raw_pair_jets : RawPairJets := by
  intro D p hn
  let z := p.1
  let x := p.2.1
  let u := p.2.2
  obtain ⟨z₁,x₁,u₁⟩ := one D (fun _ => p) contDiff_const z x u 0 0 0 0 0
    (Jet2.const z) (Jet2.const x) (Jet2.const u)
  have sm : ContDiff ℝ ∞ (fun t => scaledStep D t p) :=
    (scaled_smooth D).comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨z₂,x₂,u₂⟩ := one D (fun t => scaledStep D t p) sm _ _ _ _ _ _ _ _ z₁ x₁ u₁
  have nz : - - x ≠ 0 := by simpa using hn
  have Lj := x₂.log nz
  have drive : -normalH D z = slope D z*beta D z := by
    unfold beta
    field_simp [(slope_pos D z).ne']
  refine ⟨?_,?_,?_,?_⟩
  · convert z₂ using 1 <;> first | rfl | ring
  · convert x₂.first using 1 <;> first | rfl | ring
  · convert Lj using 1 <;> try rfl
    all_goals dsimp only [z,x,u] at drive ⊢
    all_goals simp only [neg_neg,drive]
    all_goals field_simp [hn]; ring
  · convert u₂ using 1 <;> try rfl
    all_goals dsimp only [z,x,u] at drive ⊢
    all_goals try simp only [drive]
    all_goals ring

example : type_of% raw_pair_jets = RawPairJets := rfl
#print axioms raw_pair_jets
end EoS.R4

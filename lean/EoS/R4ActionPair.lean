module

public import EoS.R4ActionJets
public import EoS.R4ActionHomological

@[expose] public section
noncomputable section
namespace EoS.R4.Action

open EoS.R3.Action Set Filter
open scoped ContDiff Topology

theorem gd_scaled (lam h φ ψ t : ℝ) (p : Phase) :
    gd lam h φ ψ (t^2) (t*p.1,t*p.2) =
    (t*(scaled lam h (3*φ) (4*ψ) t p).1,t*(scaled lam h (3*φ) (4*ψ) t p).2) := by
  let d := hasDerivAt_id (t*p.1)
  let e := hasDerivAt_id (t*p.2)
  have dx := ((((((d.pow 2).const_mul ((2+t*p.2+lam*(t*p.2)^2/2))).div_const 2).add
    ((d.pow 3).const_mul φ)).add ((d.pow 4).const_mul ψ)).add_const (t^2*(-(t*p.2)+h*(t*p.2)^2/2)))
  have sr := (e.const_add 2).add (((e.pow 2).const_mul lam).div_const 2)
  have gr := ((sr.mul_const ((t*p.1)^2)).div_const 2).add_const (φ*(t*p.1)^3)
  have hr := e.neg.add (((e.pow 2).const_mul h).div_const 2)
  have dr := (gr.add_const (ψ*(t*p.1)^4)).add (hr.const_mul (t^2))
  have dxh : HasDerivAt (fun x => loss lam h φ ψ (t^2) x (t*p.2)) _ (t*p.1) := dx
  have drh : HasDerivAt (fun r => loss lam h φ ψ (t^2) (t*p.1) r) _ (t*p.2) := dr
  dsimp only [gd,Prod.fst,Prod.snd]
  rw [dxh.deriv,drh.deriv]
  unfold scaled
  congr 1 <;> dsimp <;> ring

private theorem next_jets (lam h C D : ℝ) (x u : ℝ → ℝ)
    (a b c p v w : ℝ) (X : Jet2 x a b c) (U : Jet2 u p v w) :
    let m := p+C*a
    let n := lam/2*p^2+D*a^2
    let f := 1-a^2/2
    let V := -(h+lam/2*a^2)*p
    Jet2 (fun t => (scaled lam h C D t (x t,u t)).1)
      (-a) (-b-a*m) (-c-2*b*m-a*(2*(v+C*b)+2*n)) ∧
    Jet2 (fun t => (scaled lam h C D t (x t,u t)).2)
      p (v+f) (w-2*a*b+2*V) := by
  let T := Jet2.time
  let m := U.add ((Jet2.const C).mul X)
  let n := ((Jet2.const (lam/2)).mul U.sq).add ((Jet2.const D).mul X.sq)
  let mult := ((Jet2.const 1).add (T.mul m)).add (T.sq.mul n)
  let x' := X.neg.mul mult
  let f := (Jet2.const 1).sub ((Jet2.const (1/2)).mul X.sq)
  let V := (((Jet2.const h).add ((Jet2.const (lam/2)).mul X.sq)).neg).mul U
  let u' := (U.add (T.mul f)).add (T.sq.mul V)
  constructor
  · convert x' using 1 <;> first | rfl | ring
  · convert u' using 1 <;> first | rfl | ring

def qA (a : ℝ) := a^2
def force (a : ℝ) := 1-a^2/2
def pairJL (lam C D a u : ℝ) :=
  force a+(lam-1)*u^2+2*(D-C^2)*a^2-C*a*u
def pairJU (lam h C a u : ℝ) :=
  -(2*h+(lam+1)*a^2)*u-C*a^3

theorem pair_amp_first (lam h C D : ℝ) (p : Phase) :
    HasDerivAt (fun t => (pair lam h C D t p).1) (2*p.1*p.2) 0 := by
  obtain ⟨x₁,u₁⟩ := next_jets lam h C D _ _ _ _ _ _ _ _ (Jet2.const p.1) (Jet2.const p.2)
  obtain ⟨x₂,_⟩ := next_jets lam h C D _ _ _ _ _ _ _ _ x₁ u₁
  convert x₂.first using 1 <;> first | rfl | ring

@[simp] theorem pair_zero (lam h C D : ℝ) (p : Phase) : pair lam h C D 0 p=p := by
  simp [pair,scaled]

theorem pair_jets (lam h C D : ℝ) (p : Phase) (hn : p.1 ≠ 0) :
    let a := p.1
    let u := p.2
    let P := pair lam h C D
    Jet2 (fun t => Real.log ((P t p).1)) (Real.log a) (2*u) (2*pairJL lam C D a u) ∧
    Jet2 (fun t => (P t p).2) u (2*force a) (2*pairJU lam h C a u) := by
  obtain ⟨x₁,u₁⟩ := next_jets lam h C D _ _ _ _ _ _ _ _ (Jet2.const p.1) (Jet2.const p.2)
  obtain ⟨x₂,u₂⟩ := next_jets lam h C D _ _ _ _ _ _ _ _ x₁ u₁
  have v0 : - -p.1 ≠ 0 := by simpa using hn
  have res := x₂.log v0
  constructor
  · convert res using 1 <;> try rfl
    all_goals simp only [neg_neg,pairJL,force]
    all_goals field_simp [hn]
    all_goals ring
  · convert u₂ using 1 <;> first | rfl | (dsimp only [pairJU,force]; ring)

end EoS.R4.Action

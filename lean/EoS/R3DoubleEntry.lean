module

public import EoS.R3DoubleEntryStatement

@[expose] public section
noncomputable section
namespace EoS.R3.DoubleEntry
open EoS.TwoModeData

def halfApply (y : Valley) (x : Normal) : Normal :=
  let v := applySym (psi y) x
  (x.1+v.1/2,x.2+v.2/2)

theorem update (ε : ℝ) (p : State) :
    let x := p.1
    let y := p.2
    let m := halfApply y x
    let n := halfApply y m
    let q := step ε p
    q.1 = (-n.1,-n.2) ∧
      psi q.2 = ((psi y).1+2*ε-m.1*x.1,
        (psi y).2.1-(m.1*x.2+m.2*x.1)/2,
        (psi y).2.2+2*ε-m.2*x.2) := by
  rcases p with ⟨⟨u,v⟩,a,b,c⟩
  have dm (a b : ℝ) : deriv (HMul.hMul a : ℝ → ℝ) b=a := by
    simp
  have da (a b : ℝ) : deriv (HAdd.hAdd a : ℝ → ℝ) b=1 :=
    ((hasDerivAt_id b).const_add a).deriv
  have ds (a b : ℝ) : deriv (HSub.hSub a : ℝ → ℝ) b = -1 :=
    ((hasDerivAt_id b).const_sub a).deriv
  simp only [step,L,g,h,halfApply,applySym,psi]
  simp (disch := fun_prop) only [deriv_fun_add,deriv_fun_sub,deriv_fun_mul,deriv_fun_pow,
    deriv_div_const,deriv_const,deriv_id'',dm,da,ds]
  constructor
  · ext <;> ring
  · ext <;> ring

private theorem dot_half {y : Valley} {x w : Normal} {B : ℝ}
    (eig : applySym (psi y) w = scaleVec B w) :
    dot (halfApply y x) w = (1+B/2)*dot x w := by
  have e1 := congrArg Prod.fst eig
  have e2 := congrArg Prod.snd eig
  dsimp only [applySym,scaleVec] at e1 e2
  dsimp only [dot,halfApply,applySym]
  linear_combination x.1/2*e1 + x.2/2*e2

private theorem advance {ε B : ℝ} {p : State} {w : Normal} (orth : dot p.1 w=0)
    (eig : applySym (psi p.2) w = scaleVec B w) :
    dot (step ε p).1 w=0 ∧ applySym (psi (step ε p).2) w=scaleVec (B+2*ε) w := by
  let m := halfApply p.2 p.1
  let n := halfApply p.2 m
  have hm : dot m w=0 := by rw [dot_half eig,orth,mul_zero]
  have hn : dot n w=0 := by rw [dot_half eig,hm,mul_zero]
  obtain ⟨x',y'⟩ := update ε p
  have e1 := congrArg Prod.fst eig
  have e2 := congrArg Prod.snd eig
  dsimp only [applySym,scaleVec] at e1 e2
  constructor
  · change (step ε p).1 = (-n.1,-n.2) at x'
    rw [x']; dsimp only [dot] at hn ⊢; linarith
  · change psi (step ε p).2 = ((psi p.2).1+2*ε-m.1*p.1.1,_ ,_) at y'
    rw [y']; dsimp only [dot] at orth hm
    ext
    · change _ = (B+2*ε)*w.1
      change ((psi p.2).1+2*ε-m.1*p.1.1)*w.1 +
        ((psi p.2).2.1-(m.1*p.1.2+m.2*p.1.1)/2)*w.2 = _
      linear_combination e1 - m.1/2*orth - p.1.1/2*hm
    · change ((psi p.2).2.1-(m.1*p.1.2+m.2*p.1.1)/2)*w.1 +
        ((psi p.2).2.2+2*ε-m.2*p.1.2)*w.2 = (B+2*ε)*w.2
      linear_combination e2 - m.2/2*orth - p.1.2/2*hm

private theorem sharp_eigen {y : Valley} {w : Normal} {B : ℝ}
    (eig : applySym (psi y) w = scaleVec B w) :
    applySym (transverseHessian y) w = scaleVec (2+B+B^2/4) w := by
  rw [hessian_eq]
  have e1 := congrArg Prod.fst eig
  have e2 := congrArg Prod.snd eig
  dsimp only [applySym,scaleVec] at e1 e2
  ext <;> dsimp only [applySym,scaleVec,S]
  · linear_combination (1+((psi y).1+B)/4)*e1 + (psi y).2.1/4*e2
  · linear_combination (psi y).2.1/4*e1 + (1+((psi y).2.2+B)/4)*e2

theorem direction : DirectionStatement := by
  intro ε x hx w
  have hw : w ≠ (0,0) := by
    intro h
    apply hx
    have hu := congrArg Prod.fst h
    have hv := congrArg Prod.snd h
    dsimp [w,perpendicular] at hu hv
    exact Prod.ext hv (by linarith)
  refine ⟨hw,fun k => ?_⟩
  have inv (k : ℕ) :
      dot (orbit ε x k).1 w=0 ∧ applySym (psi (orbit ε x k).2) w=scaleVec (2*k*ε) w := by
    induction k with
    | zero =>
      simp only [orbit,w,perpendicular,dot,applySym,psi,scaleVec,Nat.cast_zero]
      constructor
      · ring
      · ext <;> ring
    | succ k ih =>
      have d := advance (ε:=ε) ih.1 ih.2
      rw [orbit,Nat.cast_succ,show 2*((k:ℝ)+1)*ε=2*k*ε+2*ε by ring]
      exact d
  obtain ⟨ho,hi⟩ := inv k
  refine ⟨ho,hi,?_⟩
  convert sharp_eigen hi using 2; ring

theorem obstruction : ObstructionStatement := by
  intro ε he x hx
  let w := perpendicular x
  have hw : w ≠ (0,0) := (direction ε x hx).1
  constructor
  · intro k y
    let B := 2*(k:ℝ)*ε
    have eig : applySym (psi y) w=scaleVec B w := ((direction ε x hx).2 k).2.1
    have e1 := congrArg Prod.fst eig
    have e2 := congrArg Prod.snd eig
    have n : 0 < w.1^2+w.2^2 := by
      by_contra! h
      have h1 : w.1=0 := by nlinarith [sq_nonneg w.1,sq_nonneg w.2]
      have h2 : w.2=0 := by nlinarith [sq_nonneg w.1,sq_nonneg w.2]
      exact hw (Prod.ext h1 h2)
    have idn : B*(w.1^2+w.2^2) = y.1*(w.1^2+w.2^2)+
        y.2.1*(w.1^2-w.2^2)+y.2.2*(2*w.1*w.2) := by
      dsimp only [applySym,psi,scaleVec] at e1 e2
      linear_combination -w.1*e1-w.2*e2
    have d1 : |w.1^2-w.2^2| ≤ w.1^2+w.2^2 :=
      abs_le.mpr ⟨by linarith [sq_nonneg w.1],by linarith [sq_nonneg w.2]⟩
    have d2 : |2*w.1*w.2| ≤ w.1^2+w.2^2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (w.1+w.2)],by nlinarith [sq_nonneg (w.1-w.2)]⟩
    apply (mul_le_mul_iff_left₀ n).mp
    rw [idn]
    have bd (s t : ℝ) (h : |t| ≤ w.1^2+w.2^2) : s*t ≤ |s| *(w.1^2+w.2^2) :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h (abs_nonneg _)))
    linarith only [bd y.2.1 _ d1,bd y.2.2 _ d2,mul_le_mul_of_nonneg_right (le_abs_self y.1) n.le]
  · intro k N _
    simp only [((direction ε x hx).2 _).1,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,zero_div]

/-- The measured loss data admit the constant projected valley path and
    positive definite covariance twice the identity at the double threshold. -/
theorem stationary_data :
    transverseHessian (0,0,0)=scale 2 identity ∧ pd (scale 2 identity) ∧
    gradH.1+(adj (scale 2 identity)).1/2=0 ∧
    gradH.2.1+(adj (scale 2 identity)).2.1/2=0 ∧
    gradH.2.2+(adj (scale 2 identity)).2.2/2=0 := by
  refine ⟨hessian_zero,?_,?_⟩
  · intro x hx
    have d := identity_pd x hx
    dsimp [identity,scale] at d ⊢
    linarith
  · norm_num [gradH_eq,adj,identity,scale]

theorem natural_witness : WitnessStatement := by
  intro ε he x
  refine ⟨?_,hessian_zero,?_⟩
  · intro eq
    exact (Real.sqrt_pos.mpr he).ne' (congrArg Prod.fst eq)
  · change (Real.sqrt ε)^2+(Real.sqrt ε)^2=_
    rw [Real.sq_sqrt he.le]; ring

#print axioms direction
#print axioms obstruction
#print axioms natural_witness
end EoS.R3.DoubleEntry

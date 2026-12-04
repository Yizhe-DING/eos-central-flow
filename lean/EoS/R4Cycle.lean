module

public import EoS.R4CycleStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Cycle

theorem gd_eq (A B D C ε x y : ℝ) : gd A B D C ε (x,y) =
    (-(1+A*y+D*y^2/2)*x, y-(A+D*y)*x^2/2+ε*(B-C*y)) := by
  let X := hasDerivAt_id x
  let Y := hasDerivAt_id y
  have hx := (((X.pow 2).const_mul (2+A*y+D*y^2/2)).div_const 2).add_const (ε*(-B*y+C*y^2/2))
  have hy := (((((Y.const_mul A).const_add 2).add (((Y.pow 2).const_mul D).div_const 2)).mul_const (x^2)).div_const 2).add
    (((Y.const_mul (-B)).add (((Y.pow 2).const_mul C).div_const 2)).const_mul ε)
  change HasDerivAt (fun v => loss A B D C ε v y) _ x at hx
  change HasDerivAt (loss A B D C ε x) _ y at hy
  simp only [gd, hx.deriv,hy.deriv,id_eq]
  congr 1 <;> ring

private theorem path {f g : ℝ → ℝ} {v w : ℝ} (A B D C ε : ℝ)
    (hf : HasDerivAt f v 0) (hg : HasDerivAt g w 0) (hz : g 0=0) :
    HasDerivAt (fun t => (gd A B D C ε (f t,g t)).1) (-v-A*f 0*w) 0 ∧
    HasDerivAt (fun t => (gd A B D C ε (f t,g t)).2)
      (-(A*f 0)*v + (1-D*(f 0)^2/2-ε*C)*w) 0 := by
  simp only [gd_eq]
  have dx := ((((hg.const_mul A).const_add 1).add (((hg.pow 2).const_mul D).div_const 2)).neg).mul hf
  have dy := (hg.sub (((((hg.const_mul D).const_add A).mul (hf.pow 2))).div_const 2)).add
    ((((hg.const_mul C).neg).const_add B).const_mul ε)
  constructor
  · convert dx using 1; simp [hz]; ring
  · convert dy using 1; simp [hz]; ring

theorem even_cycle : EvenCycleStatement := by
  intro A B D C hA hB
  let S := 2*B/A
  let H := D*S/2+C
  let k := kappa A B D C
  have hS : 0<S := by dsimp [S]; positivity
  have hk : k=S*A^2-H := by dsimp [S,H,k,kappa]; ring
  let μ := min (1/(2*(1+|k|+|H|))) (S*A^2/(1+H^2))
  have hμ : 0<μ := lt_min (by positivity) (by positivity)
  refine ⟨μ,hμ,?_⟩
  intro ε he hsmall
  let x := Real.sqrt (ε*S)
  have hx : 0<x := Real.sqrt_pos.mpr (mul_pos he hS)
  have xx : x^2=ε*S := Real.sq_sqrt (mul_nonneg he.le hS.le)
  have eqAB : A*S=2*B := by dsimp [S]; field_simp
  have ht := (le_div_iff₀ (show 0<2*(1+|k|+|H|) by positivity)).mp
    (hsmall.trans (min_le_left _ _))
  have ht' := (le_div_iff₀ (show 0<1+H^2 by positivity)).mp
    (hsmall.trans (min_le_right _ _))
  have pos : 0<1+ε*k := by
    nlinarith only [ht,mul_le_mul_of_nonneg_left (neg_abs_le k) he.le,
      mul_nonneg he.le (abs_nonneg H),he]
  have trpos : 0<2-ε*H := by
    nlinarith only [ht,mul_le_mul_of_nonneg_left (le_abs_self H) he.le,
      mul_nonneg he.le (abs_nonneg k),he]
  have disc : (2-ε*H)^2<4*(1+ε*k) := by
    rw [hk]
    nlinarith only [mul_le_mul_of_nonneg_left ht' he.le,sq_pos_of_pos he,mul_pos he (mul_pos hS (sq_pos_of_pos hA))]
  let T := gd A B D C ε
  have p : T (x,0)=(-x,0) := by
    simp only [T,gd_eq]; simp [xx]; nlinarith only [congrArg (fun z : ℝ => ε*z) eqAB]
  have m : T (-x,0)=(x,0) := by
    simp only [T,gd_eq]; simp [xx]; nlinarith only [congrArg (fun z : ℝ => ε*z) eqAB]
  refine ⟨hx,p,m,?_⟩
  let j := A*x
  let d := 1-ε*H
  let a := 1-j^2
  let b := j*(1+d)
  let c := -b
  let d₂ := d^2-j^2
  have det : a*d₂-b*c=(1+ε*k)^2 := by
    dsimp [a,b,c,d₂,d,j]; rw [hk]
    have jj : (A*x)^2=ε*S*A^2 := by rw [mul_pow,xx]; ring
    linear_combination (2*(1-ε*H)+(A*x)^2+ε*S*A^2)*jj
  refine ⟨a,b,c,d₂,?_,?_,det,pos,?_,?_⟩
  · intro v w
    have X : HasDerivAt (fun t : ℝ => x+t*v) v 0 := by simpa using ((hasDerivAt_id (0:ℝ)).mul_const v).const_add x
    have Y : HasDerivAt (fun t : ℝ => t*w) w 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const w
    let P (t : ℝ) := T (x+t*v,t*w)
    have p0 : P 0=(-x,0) := by simpa [P] using p
    have e1 := path A B D C ε X Y (by simp)
    have e2 := path A B D C ε e1.1 e1.2 (show (P 0).2=0 by rw [p0])
    change HasDerivAt _ _ _ ∧ HasDerivAt _ _ _ at e2
    have v0 : (gd A B D C ε (x,0)).1 = -x := congrArg Prod.fst p
    simp only [zero_mul,add_zero,v0,neg_sq] at e2
    constructor
    · convert e2.1 using 1
      dsimp [a,b,d,j,H]; simp only [mul_pow,xx]; ring_nf; rw [xx]; ring
    · convert e2.2 using 1
      dsimp [c,b,d₂,d,j,H]; simp only [mul_pow,xx]; ring_nf; rw [xx]; ring
  · have eq1 : (a+d₂)^2-4*(a*d₂-b*c) =
        (2-ε*H)^2*((2-ε*H)^2-4*(1+ε*k)) := by
      dsimp [a,b,c,d₂,d,j]; rw [hk]; linear_combination
        (-4*A^2*(2-ε*H)^2)*xx
    nlinarith only [eq1,mul_neg_of_pos_of_neg (sq_pos_of_pos trpos) (sub_neg.mpr disc)]
  · intro hn
    rw [det]
    nlinarith only [mul_neg_of_pos_of_neg he hn,mul_pos pos (neg_pos.mpr (mul_neg_of_pos_of_neg he hn))]
  · intro hp
    rw [det]
    nlinarith only [mul_pos he hp,sq_nonneg (ε*k)]

end EoS.R4.Cycle

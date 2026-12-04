module

public import EoS.R4ExitSharpJet

@[expose] public section
noncomputable section
namespace EoS.R4.Exit

private theorem controls {ε q y : ℝ} (he : 0<ε) (hq : 0<q) (hy : |y|≤1/4) (hV : ε≤en ε q y) :
    0≤pot ε q ∧ pot ε q≤en ε q y ∧ y^2≤en ε q y ∧ q≤10*en ε q y := by
  obtain ⟨p,_,u⟩ := pot_bounds he hq
  have n := (normal_bounds hy).1
  dsimp only [en] at *
  exact ⟨p,by linarith [sq_nonneg y],by linarith,by linarith [sq_nonneg y]⟩

theorem small_coords (d : ℝ) (hd : 0<d) :
    ∃ R : ℝ, 0<R ∧ ∀ ε q y : ℝ, 0<ε → 0<q → |y|≤1/4 → ε≤en ε q y → en ε q y≤R →
      dist ((ε,q,y):ExitCoords) 0<d := by
  refine ⟨min (d/20) ((d/2)^2),lt_min (by positivity) (by positivity),?_⟩
  intro ε q y he hq hy hV hR
  obtain ⟨_,_,a,b⟩ := controls he hq hy hV
  obtain ⟨m,s⟩ := le_min_iff.mp hR
  have ay : |y|<d := by
    by_contra! h
    have := pow_le_pow_left₀ hd.le h 2
    rw [sq_abs] at this
    nlinarith only [a,s,this,sq_pos_of_pos hd]
  rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
  simpa only [Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,abs_of_pos he,abs_of_pos hq] using
    (show ε<d ∧ q<d ∧ |y|<d from ⟨by linarith only [m,hV,hd],by linarith only [b,m,hd],ay⟩)

theorem adjusted_close (j τ : ℝ) (hτ : 0<τ) :
    ∃ R : ℝ, 0<R ∧ ∀ ε q y : ℝ, 0<ε → 0<q → |y|≤1/4 → ε≤en ε q y → en ε q y≤R →
      |adjusted j ε q y-en ε q y|≤τ*en ε q y := by
  let L := |2+4*j|+10*|(-1/3:ℝ)+2*j|+4/3
  have lp : 0<L := by dsimp [L]; positivity
  obtain ⟨R,rp,small⟩ := small_coords (τ/L) (div_pos hτ lp)
  refine ⟨R,rp,?_⟩
  intro ε q y he hq hy hV hR
  obtain ⟨p,up,ys,uq⟩ := controls he hq hy hV
  have sd := small ε q y he hq hy hV hR
  rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at sd
  have ay : |y|≤τ/L := by simpa [Real.dist_eq] using sd.2.2.le
  let A := 2+4*j
  let B := (-1/3:ℝ)+2*j
  have eqn : adjusted j ε q y-en ε q y=y*(A*y^2+B*q+(4/3)*pot ε q) := by
    dsimp [adjusted,A,B]; ring
  have g : |A*y^2+B*q+(4/3)*pot ε q|≤L*en ε q y := by
    have h := (abs_add_le (A*y^2+B*q) ((4/3)*pot ε q)).trans
      (add_le_add_left (abs_add_le (A*y^2) (B*q)) _)
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg y),abs_of_pos hq,abs_of_nonneg p,
      abs_of_pos (by norm_num : (0:ℝ)<4/3)] at h
    change _≤(|A|+10*|B|+4/3)*en ε q y
    linarith only [h,mul_le_mul_of_nonneg_left ys (abs_nonneg A),
      mul_le_mul_of_nonneg_left uq (abs_nonneg B),up]
  rw [eqn,abs_mul]
  have m := mul_le_mul_of_nonneg_left g (abs_nonneg y)
  have f := mul_le_mul_of_nonneg_right ((le_div_iff₀ lp).mp ay) (he.le.trans hV)
  linarith only [m,f]

end EoS.R4.Exit

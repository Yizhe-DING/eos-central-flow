module

public import EoS.R4GaussianSquareStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Gaussian
open Set MeasureTheory ProbabilityTheory

private theorem abs_mul_bound {x y A B : ℝ} (hx : |x|≤A) (hy : |y|≤B) :
    x*y≤A*B := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

theorem norm_square (e : Plane) : ‖e‖^2≤square e := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  by_cases h : |e.1|≤|e.2|
  · rw [max_eq_right h,sq_abs]; unfold square; linarith only [sq_nonneg e.1]
  · rw [max_eq_left (le_of_not_ge h),sq_abs]; unfold square; linarith only [sq_nonneg e.2]

private theorem det_step {δ L : ℝ} {e d : Plane} (hl : 1≤L) (hp : 0<δ) (hs : δ≤1)
    (he : ‖e‖≤1) (hd : ‖d-e‖≤L*δ^2*‖e‖+2*L*δ^3) :
    square d≤(1+4*L*δ^2)*square e+(8*L+18*L^2)*δ^3 ∧ |d.2|≤1+3*L := by
  let b := L*δ^2*‖e‖+2*L*δ^3
  have lp : 0<L := by linarith
  have bpos : 0≤b := by dsimp [b]; positivity
  have d2 := pow_le_one₀ hp.le hs (n:=2)
  have d3 := pow_le_one₀ hp.le hs (n:=3)
  have d32 : δ^3≤δ^2 := by nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg δ)]
  have bsmall : b≤3*L*δ^2 := by dsimp [b]; nlinarith only [mul_le_mul_of_nonneg_left he (mul_nonneg lp.le (sq_nonneg δ)),mul_le_mul_of_nonneg_left d32 lp.le]
  have bb := pow_le_pow_left₀ bpos bsmall 2
  have b2 : b^2≤9*L^2*δ^3 := by
    have d4 : δ^4≤δ^3 := by nlinarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg hp.le 3)]
    nlinarith only [bb,mul_le_mul_of_nonneg_left d4 (sq_nonneg L)]
  have factor : 2*‖e‖*b ≤ 2*L*δ^2*square e +4*L*δ^3 := by
    dsimp [b]
    nlinarith only [mul_le_mul_of_nonneg_left (norm_square e) (mul_nonneg lp.le (sq_nonneg δ)),
      mul_le_mul_of_nonneg_right he (mul_nonneg lp.le (pow_nonneg hp.le 3))]
  have one (u w : ℝ) (hu : |u|≤‖e‖) (hw : |w-u|≤b) :
      w^2≤u^2+2*L*δ^2*square e+(4*L+9*L^2)*δ^3 := by
    have ab := abs_mul_bound hu hw
    have sq := pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs] at sq
    nlinarith only [factor,ab,sq,b2]
  have f : |d.1-e.1|≤b := (norm_fst_le (d-e)).trans hd
  have s : |d.2-e.2|≤b := (norm_snd_le (d-e)).trans hd
  refine ⟨?_,?_⟩
  · have x := one _ _ (norm_fst_le e) f
    have y := one _ _ (norm_snd_le e) s
    unfold square at *; linarith only [x,y]
  · have h := abs_add_le (d.2-e.2) e.2
    rw [sub_add_cancel] at h
    have ey : |e.2|≤1 := (norm_snd_le e).trans he
    linarith only [h,s,bsmall,mul_le_mul_of_nonneg_left d2 lp.le,ey]

private theorem gauss_second (A B : ℝ) (ha : 0≤A) (hb : 0≤B) :
    (∫⁻ g : ℝ, ENNReal.ofReal (A+B*g^2) ∂gaussianReal 0 1)=ENNReal.ofReal (A+B) := by
  have int : Integrable (fun g : ℝ => g^2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ:=0) (v:=1) 2).integrable_sq
  have exp : ∫ g : ℝ, g^2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_fun_id_gaussianReal (μ:=0) (v:=1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa using h
  have full : Integrable (fun g : ℝ => A+B*g^2) (gaussianReal 0 1) := (integrable_const A).add (int.const_mul B)
  rw [←ofReal_integral_eq_lintegral_ofReal full (Filter.Eventually.of_forall (fun g => add_nonneg ha (mul_nonneg hb (sq_nonneg g))))]
  rw [integral_add (integrable_const _) (int.const_mul B),integral_const,probReal_univ,one_smul,integral_const_mul,exp,mul_one]

theorem square_transition : SquareStatement := by
  intro L r a hL hr hr1 ha
  have lp : 0<L := by linarith
  let A := 8*L+18*L^2
  let B := (1+3*L)*L+L^2
  let C := 1+4*L+A/r^2+B/r^2+1/a^2
  have ap : 0≤A := by dsimp [A]; positivity
  have bp : 0≤B := by dsimp [B]; positivity
  have hn : 1≤C := by dsimp [C]; linarith [div_nonneg ap (sq_nonneg r),div_nonneg bp (sq_nonneg r),one_div_pos.mpr (sq_pos_of_pos ha)]
  refine ⟨C,hn,?_⟩
  intro δ τ e d S inc hp ht he hd bound local'
  obtain ⟨det,dm⟩ := det_step hL hp ht (he.trans hr1) hd
  let floor := (1+C*δ^2)*square e/r^2+C*δ^3
  have se : 0≤square e := by unfold square; positivity
  have cp : 0<C := by linarith
  have fl : 0≤floor := by dsimp [floor]; positivity
  have c4 : 4*L≤C := by dsimp [C]; linarith [div_nonneg ap (sq_nonneg r),div_nonneg bp (sq_nonneg r),one_div_pos.mpr (sq_pos_of_pos ha)]
  have cA : A/r^2≤C := by dsimp [C]; linarith [div_nonneg bp (sq_nonneg r),one_div_pos.mpr (sq_pos_of_pos ha)]
  have cB : B/r^2≤C := by dsimp [C]; linarith [div_nonneg ap (sq_nonneg r),one_div_pos.mpr (sq_pos_of_pos ha)]
  have ca : 1/a^2≤C := by dsimp [C]; linarith [div_nonneg ap (sq_nonneg r),div_nonneg bp (sq_nonneg r)]
  have sd : square d/r^2≤floor := by
    have m := mul_le_mul_of_nonneg_right c4 (mul_nonneg (sq_nonneg δ) se)
    have m' : (1+4*L*δ^2)*square e≤(1+C*δ^2)*square e := by linarith only [m]
    have n := div_le_div_of_nonneg_right det (sq_nonneg r)
    rw [add_div] at n
    dsimp only [floor]
    have eq : A*δ^3/r^2=A/r^2*δ^3 := by ring
    change _≤(1+4*L*δ^2)*square e/r^2+A*δ^3/r^2 at n
    rw [eq] at n
    linarith only [n,div_le_div_of_nonneg_right m' (sq_nonneg r),mul_le_mul_of_nonneg_right cA (pow_nonneg hp.le 3)]
  have point (g : ℝ) : (S g+S (-g))/2 ≤ floor+C*(τ*g)^2 := by
    by_cases small : |τ*g|≤a
    · obtain ⟨inc1,incsum,u1⟩ := local' g small
      obtain ⟨inc2,_,u2⟩ := local' (-g) (by simpa using small)
      simp only [mul_neg,abs_neg] at inc2
      have q1 := pow_le_pow_left₀ (abs_nonneg _) inc1 2
      have q2 := pow_le_pow_left₀ (abs_nonneg _) inc2 2
      rw [sq_abs,mul_pow,sq_abs] at q1 q2
      have cterm := abs_mul_bound dm incsum
      have avg : (d.1^2+(d.2+inc g)^2)+(d.1^2+(d.2+inc (-g))^2) ≤ 2*(square d+B*(τ*g)^2) := by
        dsimp [square,B]
        nlinarith only [q1,q2,cterm]
      have m := add_le_add u1 u2
      rw [←add_div] at m
      have n := m.trans (div_le_div_of_nonneg_right avg (sq_nonneg r))
      have eq : 2*(square d+B*(τ*g)^2)/r^2=2*(square d/r^2+B/r^2*(τ*g)^2) := by ring
      rw [eq] at n
      linarith only [n,sd,mul_le_mul_of_nonneg_right cB (sq_nonneg (τ*g))]
    · have h := pow_le_pow_left₀ ha.le (le_of_lt (lt_of_not_ge small)) 2
      rw [sq_abs] at h
      have n := (one_le_div (sq_pos_of_pos ha)).2 h
      have eq : (τ*g)^2/a^2=1/a^2*(τ*g)^2 := by ring
      rw [eq] at n
      linarith only [n,mul_le_mul_of_nonneg_right ca (sq_nonneg (τ*g)),fl,(bound g).2,(bound (-g)).2]
  calc
    _ ≤ ∫⁻ g : ℝ, ENNReal.ofReal (floor+(C*τ^2)*g^2) ∂gaussianReal 0 1 := by
      apply lintegral_mono
      intro g
      change (ENNReal.ofReal (S g)+ENNReal.ofReal (S (-g)))/2 ≤ _
      rw [←ENNReal.ofReal_add (bound g).1 (bound (-g)).1,←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [point g])
    _ = _ := by
      rw [gauss_second _ _ fl (mul_nonneg cp.le (sq_nonneg τ))]
      congr 1; dsimp [floor]; ring

example : type_of% square_transition = SquareStatement := rfl
#print axioms square_transition
end EoS.R4.Gaussian

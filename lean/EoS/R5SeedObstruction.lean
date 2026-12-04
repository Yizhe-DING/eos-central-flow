module

public import EoS.R5SeedObstructionStatement

public section
noncomputable section
namespace EoS.R5.SeedObstruction

private theorem gX (x y : ℝ) : HasDerivAt (fun X => g (X,y)) ((2+y)*x) x := by
  convert (((hasDerivAt_id x).pow 2).const_mul (2+y)).div_const 2 using 1
  · rfl
  · norm_num
    ring

private theorem gY (x y : ℝ) : HasDerivAt (fun Y => g (x,Y)) (x^2/2) y := by
  convert (((hasDerivAt_id y).const_add 2).mul_const (x^2)).div_const 2 using 1
  · rfl
  · norm_num

private theorem hX (x y : ℝ) : HasDerivAt (fun X => h (X,y)) ((2+y)*(-1+x)) x := by
  have d := hasDerivAt_id x
  convert ((d.neg.add ((d.pow 2).div_const 2)).const_mul (2+y)).const_add (-y) using 1
  · rfl
  · norm_num

private theorem hY (x y : ℝ) : HasDerivAt (fun Y => h (x,Y)) (-1-x+x^2/2) y := by
  have d := hasDerivAt_id y
  convert d.neg.add ((d.const_add 2).mul_const (-x+x^2/2)) using 1
  · rfl
  · norm_num
    ring

private theorem dx_g (x y : ℝ) : dx g (x,y) = (2+y)*x := (gX _ _).deriv
private theorem dy_g (x y : ℝ) : dy g (x,y) = x^2/2 := (gY _ _).deriv

private theorem sharp_eq (y : ℝ) : sharp y = 2+y := by
  unfold sharp dx
  change deriv (fun x => dx g (x,y)) 0 = 2+y
  simp only [dx_g]
  simp

private theorem center_eq (ε y : ℝ) (hy : 0 < 2+y) : center ε y = ε := by
  unfold center
  rw [show dx h (0,y) = _ from (hX _ _).deriv, sharp_eq]
  field_simp [hy.ne']
  ring

theorem geometry : GeometryStatement := by
  have ds : deriv sharp 0 = 1 := by
    rw [show sharp = fun y : ℝ => 2+y from funext sharp_eq]
    exact ((hasDerivAt_id (0:ℝ)).const_add 2).deriv
  have dh : deriv valleyH 0 = -1 := by
    rw [show valleyH = fun y : ℝ => -y by funext y; simp [valleyH,h]]
    exact (hasDerivAt_id (0:ℝ)).neg.deriv
  have sig : sigmaSq 0 = 2 := by norm_num [sigmaSq,ds,dh]
  refine ⟨by unfold g; fun_prop, by unfold h; fun_prop, ?_, by norm_num [sharp_eq], ds, dh, sig, ?_⟩
  · intro y hy
    have pos : 0 < 2+y := by linarith [(abs_lt.mp hy).1]
    refine ⟨by simp [g], by simp [dx_g], by simp [dy_g], ?_, ?_, ?_, sharp_eq _, (sharp_eq _).symm ▸ pos, ?_, ?_⟩
    · simp only [dx,dy_g]
      simp
    · simp [dy,dx_g]
    · change deriv (fun Y => dy g (0,Y)) y = 0
      simp [dy_g]
    · intro x hx
      exact div_pos (mul_pos pos (sq_pos_of_ne_zero hx)) (by norm_num)
    · intro ε; exact center_eq _ _ pos
  · intro t
    refine ⟨rfl, ?_⟩
    simpa [central,speed,dh,sig,ds] using hasDerivAt_const t (0:ℝ)

private theorem exact_step (ε y : ℝ) (he : 0 < ε) :
    gd ε (branch ε,y) = (branch ε, y+ε+ε^2/(2*(1+ε))) := by
  let x := branch ε
  have fx : HasDerivAt (fun X => loss ε (X,y)) _ x := (gX x y).add ((hX x y).const_mul ε)
  have fy : HasDerivAt (fun Y => loss ε (x,Y)) _ y := (gY x y).add ((hY x y).const_mul ε)
  change (x - deriv (fun X => loss ε (X,y)) x, y - deriv (fun Y => loss ε (x,Y)) y) = _
  rw [fx.deriv,fy.deriv]
  ext <;> dsimp [x,branch] <;> field_simp [show 1+ε ≠ 0 by linarith] <;> ring

theorem invariant_branch : BranchStatement := by
  intro ε he
  refine ⟨fun y => exact_step ε y he, ?_, ?_⟩
  · intro k
    induction k with
    | zero => simp [orbit]
    | succ k ih =>
      unfold orbit at *
      rw [Function.iterate_succ_apply', ih, exact_step _ _ he]
      push_cast
      congr 1
      ring
  · rw [center_eq ε 0 (by norm_num), branch]
    have he1 : 0 < 1+ε := by linarith
    rw [abs_of_nonpos (by apply sub_nonpos.mpr; apply (div_le_iff₀ he1).mpr; nlinarith [sq_nonneg ε])]
    field_simp
    ring

/-- Choose ε = 1/n². The relative seed is 1/((1+ε)n³), so its logarithmic
energy grows slowly enough that ε(1+E) vanishes while the orbit moves by one. -/
theorem tracking_obstruction : TrackingObstruction := by
  intro C μ hC hμ
  let bound := max 1 (max (5/μ) (5*C^2))
  obtain ⟨n, hn⟩ := exists_nat_gt bound
  let N : ℝ := n
  have hn1 : 1 < N := lt_of_le_of_lt (le_max_left _ _) hn
  have hnμ : 5/μ < N := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn
  have hnC : 5*C^2 < N := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hn
  have hn0 : 0 < N := by linarith
  let ε := 1/N^2
  have he : 0 < ε := by dsimp [ε]; positivity
  have he1 : ε ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hn0)).mpr
    nlinarith [sq_nonneg (N-1)]
  let E := Real.log ((1+ε)*N^3)
  have heN : 0 < 1+ε := by linarith
  have hE : 0 ≤ E := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (by linarith) (one_le_pow₀ hn1.le))
  have hEN : 1+E ≤ 5*N := by
    dsimp [E]
    rw [Real.log_mul heN.ne' (pow_pos hn0 3).ne', Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos heN, Real.log_le_sub_one_of_pos hn0, hn1, he1]
  have hsmall : ε*(1+E) ≤ 5/N := calc
    ε*(1+E) ≤ ε*(5*N) := mul_le_mul_of_nonneg_left hEN he.le
    _ = 5/N := by dsimp [ε]; field_simp
  have hμ' : ε*(1+E) < μ := hsmall.trans_lt <| (div_lt_iff₀ hn0).mpr <| by
    linarith [(div_lt_iff₀ hμ).mp hnμ]
  have hmass : 0 ≤ ε*(1+E) := by positivity
  have hscale : C*Real.sqrt (ε*(1+E)) < 1 := by
    apply (sq_lt_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow,Real.sq_sqrt hmass,one_pow]
    calc
      C^2 * (ε*(1+E)) ≤ C^2*(5/N) := mul_le_mul_of_nonneg_left hsmall (sq_nonneg C)
      _ < 1 := by rw [← mul_div_assoc, div_lt_iff₀ hn0]; linarith
  have htime : ((n^2 : ℕ):ℝ)*ε = 1 := by
    push_cast
    change N^2*(1/N^2) = 1
    field_simp
  refine ⟨ε,E,n^2,he,lt_of_le_of_lt (by nlinarith [mul_nonneg he.le hE]) hμ',hE,hμ',?_,htime,?_⟩
  · change |branch ε-center ε 0| = _
    rw [(invariant_branch ε he).2.2, Real.exp_neg, Real.exp_log (mul_pos heN (pow_pos hn0 3))]
    have hs : Real.sqrt ε = 1/N := by rw [show ε = 1/N^2 from rfl, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hn0.le]
    rw [hs]
    dsimp [ε]
    field_simp
  · rw [(invariant_branch ε he).2.1,htime]
    change C*Real.sqrt (ε*(1+E)) < |((n^2:ℕ):ℝ)*(ε+ε^2/(2*(1+ε)))-0|
    rw [sub_zero,abs_of_nonneg (by positivity), mul_add ((n^2:ℕ):ℝ) ε _,htime]
    linarith [show 0 ≤ ((n^2:ℕ):ℝ)*(ε^2/(2*(1+ε))) by positivity]

example : type_of% geometry = GeometryStatement := rfl
example : type_of% invariant_branch = BranchStatement := rfl
example : type_of% tracking_obstruction = TrackingObstruction := rfl

#print axioms geometry
#print axioms invariant_branch
#print axioms tracking_obstruction

end EoS.R5.SeedObstruction

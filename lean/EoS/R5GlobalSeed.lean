module

public import EoS.R5GlobalSeedStatement
public import EoS.R5SeedObstruction

public section
noncomputable section

namespace EoS.R5.GlobalSeed

open EoS.R5.SeedObstruction (Point dx dy branch central)

private theorem s_derivative (y : ℝ) : HasDerivAt s (1+2*y) y := by
  convert ((hasDerivAt_id y).const_add 2).add ((hasDerivAt_id y).pow 2) using 1
  · rfl
  · norm_num

private theorem s_lower (y : ℝ) : 7/4 ≤ s y := by
  unfold s
  nlinarith [sq_nonneg (y+1/2)]

private theorem gX (x y : ℝ) : HasDerivAt (fun X => g (X,y)) (s y*x) x := by
  convert (((hasDerivAt_id x).pow 2).const_mul (s y)).div_const 2 using 1
  · rfl
  · norm_num
    ring

private theorem gY (x y : ℝ) : HasDerivAt (fun Y => g (x,Y)) ((1+2*y)*x^2/2) y :=
  ((s_derivative y).mul_const (x^2)).div_const 2

private theorem hX (x y : ℝ) : HasDerivAt (fun X => h (X,y)) (s y*(-1+x)) x := by
  have d := hasDerivAt_id x
  convert ((d.neg.add ((d.pow 2).div_const 2)).const_mul (s y)).const_add (-y) using 1
  · rfl
  · norm_num

private theorem hY (x y : ℝ) :
    HasDerivAt (fun Y => h (x,Y)) (-1+(1+2*y)*(-x+x^2/2)) y :=
  (hasDerivAt_id y).neg.add ((s_derivative y).mul_const (-x+x^2/2))

private theorem dx_g (x y : ℝ) : dx g (x,y) = s y*x := (gX _ _).deriv
private theorem dy_g (x y : ℝ) : dy g (x,y) = (1+2*y)*x^2/2 := (gY _ _).deriv

private theorem sharp_eq (y : ℝ) : sharp y = s y := by
  change deriv (fun x => dx g (x,y)) 0 = _
  simp [dx_g]

private theorem center_eq (ε y : ℝ) : center ε y = ε := by
  have pos : 0 < s y := by linarith [s_lower y]
  unfold center
  rw [show dx h (0,y) = _ from (hX _ _).deriv, sharp_eq]
  field_simp [pos.ne']
  ring

theorem geometry : GeometryStatement := by
  have ds : deriv sharp 0 = 1 := by
    rw [show sharp = s from funext sharp_eq, (s_derivative _).deriv]
    norm_num
  have dh : deriv valleyH 0 = -1 := by
    rw [show valleyH = fun y : ℝ => -y by funext y; simp [valleyH,h]]
    exact (hasDerivAt_id (0:ℝ)).neg.deriv
  have sig : sigmaSq 0 = 2 := by norm_num [sigmaSq,ds,dh]
  refine ⟨?_, ?_, ?_, by norm_num [sharp_eq,s], ds, dh, sig, ?_⟩
  · intro p
    have hp : AnalyticAt ℝ (fun z : Point => z.1) p := analyticAt_fst
    have hq : AnalyticAt ℝ (fun z : Point => z.2) p := analyticAt_snd
    constructor
    · unfold g s
      fun_prop
    · unfold h s
      fun_prop
  · intro p
    have pos : 0 < s p.2 := by linarith [s_lower p.2]
    refine ⟨div_nonneg (mul_nonneg pos.le (sq_nonneg _)) (by norm_num), ?_⟩
    simp [g, pos.ne']
  · intro y
    refine ⟨by simp [dx_g], by simp [dy_g], ?_, ?_, ?_, sharp_eq _, ?_, ?_, fun ε => center_eq ε y⟩
    · change deriv (fun X => dy g (X,y)) 0 = 0
      simp only [dy_g]
      simp
    · change deriv (fun Y => dx g (0,Y)) y = 0
      simp [dx_g]
    · change deriv (fun Y => dy g (0,Y)) y = 0
      simp [dy_g]
    · simpa only [sharp_eq] using s_lower y
    · change deriv (fun X => h (X,y)) 0 = -s y
      simpa using (hX 0 y).deriv
  · intro t
    refine ⟨rfl, ?_⟩
    simpa [central,speed,dh,sig,ds] using hasDerivAt_const t (0:ℝ)

private theorem exact_step (ε y : ℝ) (he : 0 < ε) :
    gd ε (branch ε,y) = (branch ε, y+ε+ε^2*(1+2*y)/(2*(1+ε))) := by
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
      have orig : orbit ε k = (branch ε,(orbit ε k).2) := Prod.ext ih.1 rfl
      have step : orbit ε (k+1) = gd ε (orbit ε k) := Function.iterate_succ_apply' _ _ _
      rw [step,orig,exact_step _ _ he]
      refine ⟨rfl, ?_⟩
      have lower := ih.2
      have nonneg : 0 ≤ (orbit ε k).2 := le_trans (by positivity) lower
      have extra : 0 ≤ ε^2*(2*(orbit ε k).2)/(2*(1+ε)) := by positivity
      dsimp
      push_cast
      rw [show ε^2*(1+2*(orbit ε k).2)/(2*(1+ε)) =
        ε^2/(2*(1+ε)) + ε^2*(2*(orbit ε k).2)/(2*(1+ε)) by ring]
      linarith only [lower, extra]
  · rw [center_eq,branch]
    have he1 : 0 < 1+ε := by linarith
    rw [abs_of_nonpos (by apply sub_nonpos.mpr; apply (div_le_iff₀ he1).mpr; nlinarith [sq_nonneg ε])]
    field_simp
    ring

theorem tracking_obstruction : TrackingObstruction := by
  intro C μ hC hμ
  obtain ⟨ε,E,k,he,heμ,hE,hsmall,hseed,htime,hfar⟩ :=
    SeedObstruction.tracking_obstruction C μ hC hμ
  have old := SeedObstruction.invariant_branch ε he
  have new := invariant_branch ε he
  refine ⟨ε,E,k,he,heμ,hE,hsmall,?_,htime,?_⟩
  · change |branch ε-center ε 0| = _
    change |branch ε-SeedObstruction.center ε 0| = _ at hseed
    rw [new.2.2, ← old.2.2, hseed]
  · rw [old.2.1 k] at hfar
    change C*Real.sqrt (ε*(1+E)) < |(k:ℝ)*(ε+ε^2/(2*(1+ε)))-0| at hfar
    change C*Real.sqrt (ε*(1+E)) < |(orbit ε k).2-0|
    have hp : 0 ≤ (k:ℝ)*(ε+ε^2/(2*(1+ε))) := by positivity
    have cmp := (new.2.1 k).2
    rw [sub_zero,abs_of_nonneg hp] at hfar
    rw [sub_zero,abs_of_nonneg (le_trans hp cmp)]
    exact hfar.trans_le cmp

example : type_of% geometry = GeometryStatement := rfl
example : type_of% invariant_branch = BranchStatement := rfl
example : type_of% tracking_obstruction = TrackingObstruction := rfl

#print axioms geometry
#print axioms invariant_branch
#print axioms tracking_obstruction

end EoS.R5.GlobalSeed

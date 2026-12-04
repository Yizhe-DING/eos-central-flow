module

public import EoS.R5StableSeedStatement

public section
noncomputable section

namespace EoS.R5.StableSeed

private theorem s_deriv (y : ℝ) : HasDerivAt GlobalSeed.s (1+2*y) y := by
  convert ((hasDerivAt_id y).const_add 2).add ((hasDerivAt_id y).pow 2) using 1
  · rfl
  · norm_num

private theorem s_lower (y : ℝ) : 7/4 ≤ GlobalSeed.s y := by
  unfold GlobalSeed.s
  nlinarith [sq_nonneg (y+1/2)]

private theorem gX (x w y : ℝ) :
    HasDerivAt (fun z => g (z,w,y)) ((GlobalSeed.s y-1)*(x-w^2)+x) x := by
  have d := hasDerivAt_id x
  convert ((((((d.sub_const (w^2)).pow 2).const_mul (GlobalSeed.s y-1)).add (d.pow 2)).add_const (w^2)).div_const 2) using 1
  · rfl
  · dsimp
    ring

private theorem gW (x w y : ℝ) :
    HasDerivAt (fun z => g (x,z,y)) (-2*w*(GlobalSeed.s y-1)*(x-w^2)+w) w := by
  have d := hasDerivAt_id w
  convert ((((((d.pow 2).const_sub x).pow 2).const_mul (GlobalSeed.s y-1)).add_const (x^2)).add (d.pow 2)).div_const 2 using 1
  · rfl
  · dsimp
    ring

private theorem gY (x w y : ℝ) :
    HasDerivAt (fun z => g (x,w,z)) ((1+2*y)*(x-w^2)^2/2) y :=
  (((((s_deriv y).sub_const 1).mul_const ((x-w^2)^2)).add_const (x^2)).add_const (w^2)).div_const 2

private theorem dx_g (x w y : ℝ) : dx g (x,w,y) = (GlobalSeed.s y-1)*(x-w^2)+x :=
  (gX _ _ _).deriv
private theorem dw_g (x w y : ℝ) : dw g (x,w,y) = -2*w*(GlobalSeed.s y-1)*(x-w^2)+w :=
  (gW _ _ _).deriv
private theorem dy_g (x w y : ℝ) : dy g (x,w,y) = (1+2*y)*(x-w^2)^2/2 :=
  (gY _ _ _).deriv

private theorem sharp_eq (y : ℝ) : sharp y = GlobalSeed.s y := by
  change deriv (fun x => dx g (x,0,y)) 0 = _
  simp only [dx_g,zero_pow (by decide : 2 ≠ 0),sub_zero]
  have d := hasDerivAt_id (0:ℝ)
  have hd : HasDerivAt (fun x : ℝ => (GlobalSeed.s y-1)*x+x) ((GlobalSeed.s y-1)*1+1) 0 :=
    (d.const_mul (GlobalSeed.s y-1)).add d
  simpa using hd.deriv

private theorem center_eq (ε y : ℝ) : center ε y = 0 := by simp [center,dx,h]

theorem geometry : GeometryStatement := by
  have ds : deriv sharp 0 = 1 := by
    rw [show sharp = GlobalSeed.s from funext sharp_eq,(s_deriv _).deriv]; norm_num
  have dh : deriv valleyH 0 = -1 := (hasDerivAt_id (0:ℝ)).neg.deriv
  have sig : sigmaSq 0 = 2 := by norm_num [sigmaSq,ds,dh]
  refine ⟨?_,?_,?_,by norm_num [sharp_eq,GlobalSeed.s],ds,dh,sig,?_⟩
  · intro p
    have hu : AnalyticAt ℝ (fun z : Point => z.2) p := analyticAt_snd
    have hx : AnalyticAt ℝ (fun z : Point => z.1) p := analyticAt_fst
    have hw : AnalyticAt ℝ (fun z : Point => z.2.1) p := analyticAt_fst.comp hu
    have hy : AnalyticAt ℝ (fun z : Point => z.2.2) p := analyticAt_snd.comp hu
    constructor
    · unfold g GlobalSeed.s
      fun_prop
    · exact hy.neg
  · rintro ⟨x,w,y⟩
    have hp : 0 ≤ GlobalSeed.s y-1 := by linarith [s_lower y]
    have hn := mul_nonneg hp (sq_nonneg (x-w^2))
    unfold g
    dsimp only
    constructor
    · positivity
    · constructor
      · intro hz
        constructor <;> nlinarith [sq_nonneg x,sq_nonneg w]
      · rintro ⟨rfl,rfl⟩; simp
  · intro y
    dsimp only
    refine ⟨by simp [dx_g], by simp [dw_g], by simp [dy_g], sharp_eq _,
      by rw [sharp_eq]; exact s_lower y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by simp [dx,h], by simp [dw,h], fun ε => center_eq ε y⟩
    · change deriv (fun w => dw g (0,w,y)) 0 = 1
      simp only [dw_g]
      have eqf : (fun w : ℝ => -2*w*(GlobalSeed.s y-1)*(0-w^2)+w) =
          fun w => (2*(GlobalSeed.s y-1))*w^3+w := by funext w; ring
      rw [eqf]
      have d := hasDerivAt_id (0:ℝ)
      have hd : HasDerivAt (fun w : ℝ => (2*(GlobalSeed.s y-1))*w^3+w) _ 0 :=
        ((d.pow 3).const_mul (2*(GlobalSeed.s y-1))).add d
      simpa using hd.deriv
    · change deriv (fun x => dw g (x,0,y)) 0 = 0
      simp [dw_g]
    · change deriv (fun w => dx g (0,w,y)) 0 = 0
      simp [dx_g]
    · change deriv (fun x => dy g (x,0,y)) 0 = 0
      simp [dy_g]
    · change deriv (fun z => dx g (0,0,z)) y = 0
      simp [dx_g]
    · change deriv (fun w => dy g (0,w,y)) 0 = 0
      simp [dy_g]
    · change deriv (fun z => dw g (0,0,z)) y = 0
      simp [dw_g]
    · change deriv (fun z => dy g (0,0,z)) y = 0
      simp [dy_g]
  · intro t
    simpa [central,speed,ds,dh,sig] using hasDerivAt_const t (0:ℝ)

private theorem step_graph (ε w y : ℝ) : gd ε (w^2,w,y)=(0,0,y+ε) := by
  let x := w^2
  have fx : HasDerivAt (fun z => loss ε (z,w,y)) _ x :=
    (gX x w y).add ((hasDerivAt_const x (-y)).const_mul ε)
  have fw : HasDerivAt (fun z => loss ε (x,z,y)) _ w :=
    (gW x w y).add ((hasDerivAt_const w (-y)).const_mul ε)
  have fy : HasDerivAt (fun z => loss ε (x,w,z)) _ y :=
    (gY x w y).add ((hasDerivAt_id y).neg.const_mul ε)
  change (x-deriv (fun z => loss ε (z,w,y)) x,
    w-deriv (fun z => loss ε (x,z,y)) w,y-deriv (fun z => loss ε (x,w,z)) y) = _
  rw [fx.deriv,fw.deriv,fy.deriv]
  simp [x]

theorem stable_orbit : OrbitStatement := by
  refine ⟨step_graph,?_⟩
  intro ε he
  refine ⟨rfl,?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have hh := step_graph ε (Real.sqrt ε) 0
    rw [Real.sq_sqrt he.le] at hh
    simpa [orbit] using hh
  | succ k hk ih =>
    have e : orbit ε (k+1) = gd ε (orbit ε k) := Function.iterate_succ_apply' _ _ _
    have zero := step_graph ε 0 ((k:ℝ)*ε)
    norm_num only [zero_pow (by decide : 2≠0)] at zero
    rw [e,ih,zero]
    push_cast
    congr 2
    ring

theorem tracking_obstruction : TrackingObstruction := by
  intro C μ hC hμ
  let bound := max 1 (max (1/μ) (C^2))
  obtain ⟨n,hn⟩ := exists_nat_gt bound
  let N : ℝ := n
  have hn1 : 1 < N := lt_of_le_of_lt (le_max_left _ _) hn
  have hμn : 1/μ < N := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn
  have hCn : C^2 < N := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hn
  have hn0 : 0 < N := by linarith
  let ε := 1/N^2
  have he : 0 < ε := by dsimp [ε]; positivity
  have hinv : 1/ε = N^2 := by dsimp [ε]; field_simp
  have hlog : Real.log (1/ε) = 2*Real.log N := by rw [hinv,Real.log_pow]; norm_num
  have Eeq : depth ε = Real.log N := by rw [depth,hlog]; ring
  have enon := Real.log_nonneg hn1.le
  have mass : ε*(1+Real.log N) ≤ 1/N := calc
    ε*(1+Real.log N) ≤ ε*N := mul_le_mul_of_nonneg_left (by linarith only [Real.log_le_sub_one_of_pos hn0]) he.le
    _ = 1/N := by dsimp [ε]; field_simp
  have small : ε*(1+Real.log N) < μ := mass.trans_lt ((div_lt_iff₀ hn0).mpr (by
    linarith [(div_lt_iff₀ hμ).mp hμn]))
  have htime : ((n^2:ℕ):ℝ)*ε = 1 := by
    push_cast
    change N^2*(1/N^2)=1
    field_simp
  have hs : Real.sqrt ε = 1/N := by
    rw [show ε = 1/N^2 from rfl,Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_sq hn0.le]
  have kn : 1 ≤ n^2 := by
    have hnn : 1 < (n:ℝ) := hn1
    have ha : 1 < n := by exact_mod_cast hnn
    nlinarith only [ha,sq_nonneg (n-1 : ℤ)]
  refine ⟨ε,Real.log N,n^2,he,lt_of_le_of_lt (by nlinarith [mul_nonneg he.le enon]) small,
    Eeq.symm,enon,by rw [hlog]; linarith,small,?_,?_,rfl,htime,?_⟩
  · change |ε-center ε 0| = _
    rw [center_eq,sub_zero,abs_of_pos he,hs,Real.exp_neg,Real.exp_log hn0]
    dsimp [ε]
    field_simp
  · exact abs_of_nonneg (Real.sqrt_nonneg _)
  · rw [(stable_orbit.2 ε he).2 _ kn,htime]
    change C*Real.sqrt (ε*(1+Real.log N)) < |1-0|
    norm_num only [sub_zero,abs_one]
    apply (sq_lt_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),one_pow]
    calc C^2*(ε*(1+Real.log N)) ≤ C^2*(1/N) := mul_le_mul_of_nonneg_left mass (sq_nonneg C)
         _ < 1 := by rw [← mul_div_assoc,div_lt_iff₀ hn0]; linarith only [hCn]

example : type_of% geometry = GeometryStatement := rfl
example : type_of% stable_orbit = OrbitStatement := rfl
example : type_of% tracking_obstruction = TrackingObstruction := rfl

#print axioms geometry
#print axioms stable_orbit
#print axioms tracking_obstruction

end EoS.R5.StableSeed

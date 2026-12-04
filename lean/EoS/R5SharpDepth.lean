module

public import EoS.R5SharpDepthStatement
public import EoS.R5GlobalSeed

public section
noncomputable section

namespace EoS.R5.SharpDepth

open EoS.R5.SeedObstruction (Point dx dy branch central)

private theorem loss_eq (ε : ℝ) : loss ε = GlobalSeed.loss (2*ε) := by
  funext p
  dsimp [loss,GlobalSeed.loss,h]
  ring

private theorem gd_eq (ε : ℝ) : gd ε = GlobalSeed.gd (2*ε) := by
  funext p
  simp only [gd,GlobalSeed.gd,loss_eq]

private theorem orbit_eq (ε : ℝ) (k : ℕ) : orbit ε k = GlobalSeed.orbit (2*ε) k := by
  simp only [orbit,GlobalSeed.orbit,gd_eq]

private theorem hX (y : ℝ) : dx h (0,y) = -2*GlobalSeed.s y := by
  have der := (GlobalSeed.geometry.2.2.1 y).2.2.2.2.2.2.2.1
  change deriv (fun x : ℝ => 2*GlobalSeed.h (x,y)) 0 = _
  rw [deriv_const_mul_field]
  change 2*dx GlobalSeed.h (0,y) = _
  rw [der]
  ring

private theorem center_eq (ε y : ℝ) : center ε y = 2*ε := by
  have geom := (GlobalSeed.geometry.2.2.1 y).2.2.2.2.2
  have pos : 0 < GlobalSeed.sharp y := by linarith [geom.2.1]
  rw [center,hX,←geom.1]
  field_simp [pos.ne']

theorem geometry : GeometryStatement := by
  have ds := GlobalSeed.geometry.2.2.2.2.1
  have dh : deriv valleyH 0 = -2 := by
    rw [show valleyH = fun y : ℝ => 2*(-y) by funext y; simp [valleyH,h,GlobalSeed.h]]
    simp
  have sig : sigmaSq 0 = 4 := by norm_num [sigmaSq,ds,dh]
  refine ⟨GlobalSeed.geometry,?_,fun ε p => congrFun (gd_eq ε) p,orbit_eq,
    fun y => ⟨hX y,fun ε => center_eq ε y⟩,dh,sig,?_⟩
  · intro p
    have old := (GlobalSeed.geometry.1 p).2
    change AnalyticAt ℝ (fun z : Point => 2*GlobalSeed.h z) p
    exact analyticAt_const.mul old
  · intro t
    norm_num [central,speed,dh,sig,ds]
    exact hasDerivAt_const t (0:ℝ)


private theorem scaled_gap (ε : ℝ) (he : 0 < ε) :
    |branch (2*ε)-center ε 0| = 4*ε^2/(1+2*ε) := by
  rw [center_eq]
  have orig := (GlobalSeed.invariant_branch (2*ε) (by positivity)).2.2
  have orig_center := (GlobalSeed.geometry.2.2.1 0).2.2.2.2.2.2.2.2 (2*ε)
  rw [orig_center] at orig
  rw [orig]
  ring

theorem identities : IdentitiesStatement := by
  intro ε he
  have hp : 0 < 1+ε := by linarith
  have hp2 : 0 < 1+2*ε := by linarith
  have hs := Real.sqrt_pos.mpr he
  refine ⟨?_,?_,scaled_gap ε he,?_⟩
  · rw [show (ε-ε^2)-branch ε = -(ε^3/(1+ε)) by unfold branch; field_simp [hp.ne']; ring]
    rw [abs_neg,abs_of_pos (by positivity)]
  · rw [(GlobalSeed.invariant_branch ε he).2.2,
        Real.log_div hs.ne' (by positivity),Real.log_div (pow_pos he 2).ne' hp.ne',
        Real.log_sqrt he.le,Real.log_pow,one_div,Real.log_inv]
    ring
  · rw [scaled_gap ε he]
    dsimp [depth]
    rw [Real.log_div hs.ne' (by positivity),Real.log_div (by positivity) hp2.ne',
        Real.log_mul (by norm_num) (pow_pos he 2).ne',Real.log_sqrt he.le,Real.log_pow,
        one_div,Real.log_inv,Real.log_div hp2.ne' (by norm_num)]
    ring

theorem endpoint : EndpointStatement := by
  intro C μ hC hμ
  let cap := min μ (min (1/16:ℝ) (1/C^2))
  have cp : 0 < cap := lt_min hμ (lt_min (by norm_num) (by positivity))
  obtain ⟨ε,E,k,he,hec,hE,hmass,hseed,htime,_⟩ :=
    GlobalSeed.tracking_obstruction C cap hC cp
  have capμ : cap ≤ μ := min_le_left _ _
  have capp : cap ≤ 1/16 := (min_le_right _ _).trans (min_le_left _ _)
  have capC : cap ≤ 1/C^2 := (min_le_right _ _).trans (min_le_right _ _)
  have es : ε < 1/16 := hec.trans_le capp
  have hs := Real.sqrt_pos.mpr he
  have idn := identities ε he
  let gap := |branch (2*ε)-center ε 0|
  have gp : 0 < gap := by dsimp [gap]; rw [idn.2.2.1]; positivity
  have gle : gap ≤ Real.sqrt ε := by
    calc gap = 4*ε^2/(1+2*ε) := idn.2.2.1
         _ ≤ ε := (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg he.le (show 0 ≤ 1-2*ε by linarith)])
         _ ≤ Real.sqrt ε := by
           apply (sq_le_sq₀ he.le hs.le).mp
           rw [Real.sq_sqrt he.le]
           nlinarith [mul_nonneg he.le (show 0 ≤ 1-ε by linarith)]
  have enon : 0 ≤ depth ε := by
    rw [← idn.2.2.2]
    exact Real.log_nonneg ((one_le_div gp).mpr gle)
  have cutoff : depth ε ≤ (3/2)*Real.log (1/ε) := by
    have hlog : Real.log ((1+2*ε)/4) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
    unfold depth
    linarith only [hlog]
  change |branch ε-GlobalSeed.center ε 0| = Real.sqrt ε * Real.exp (-E) at hseed
  have oldE : Real.log (Real.sqrt ε / |branch ε-GlobalSeed.center ε 0|) = E := by
    rw [hseed,Real.exp_neg,show Real.sqrt ε / (Real.sqrt ε * (Real.exp E)⁻¹) = Real.exp E by
      field_simp [hs.ne',(Real.exp_pos E).ne'],Real.log_exp]
  have dE : depth ε ≤ E := by
    rw [idn.2.1] at oldE
    linarith only [cutoff,oldE,Real.log_nonneg (show 1 ≤ 1+ε by linarith)]
  have small := (mul_le_mul_of_nonneg_left (add_le_add_right dE 1) he.le)
  have mass : ε*(1+depth ε) < cap := lt_of_le_of_lt (by linarith only [small]) hmass
  have less : C*Real.sqrt (ε*(1+depth ε)) < 1 := by
    apply (sq_lt_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),one_pow]
    have bound := (lt_div_iff₀ (sq_pos_of_pos hC)).mp (mass.trans_le capC)
    linarith only [bound]
  refine ⟨ε,depth ε,k,he,hec.trans_le capμ,rfl,enon,cutoff,mass.trans_le capμ,?_,htime,?_⟩
  · change gap = Real.sqrt ε * Real.exp (-depth ε)
    rw [← idn.2.2.2,Real.exp_neg,Real.exp_log (div_pos hs gp)]
    change gap = Real.sqrt ε * (Real.sqrt ε / gap)⁻¹
    field_simp
  · rw [orbit_eq]
    change C*Real.sqrt (ε*(1+depth ε)) < |(GlobalSeed.orbit (2*ε) k).2-0|
    have cmp := ((GlobalSeed.invariant_branch (2*ε) (by positivity)).2.1 k).2
    have eadd : 0 ≤ (k:ℝ)*((2*ε)^2/(2*(1+2*ε))) := by positivity
    have m : 1 ≤ (GlobalSeed.orbit (2*ε) k).2 := by
      linarith only [cmp,eadd,htime]
    rw [sub_zero,abs_of_nonneg (zero_le_one.trans m)]
    exact less.trans_le m

example : type_of% geometry = GeometryStatement := rfl
example : type_of% identities = IdentitiesStatement := rfl
example : type_of% endpoint = EndpointStatement := rfl

#print axioms geometry
#print axioms identities
#print axioms endpoint

end EoS.R5.SharpDepth

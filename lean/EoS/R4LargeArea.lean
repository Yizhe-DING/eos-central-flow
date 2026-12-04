module

public import EoS.R4LargeAreaStatement
public import EoS.R3Action
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
namespace EoS.R4
open Set Filter Topology MeasureTheory R3.Action

private def height (e v : ℝ) := Real.sqrt (2*(e-W v))
private def wedge (e v : ℝ) := Real.sqrt (2*(e+v))

private theorem triangle {e : ℝ} (he : 0<e) :
    (∫ v in -e..0, wedge e v)=(2*Real.sqrt 2/3)*e*Real.sqrt e := by
  simp only [wedge,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_left Real.sqrt,
    add_neg_cancel,add_zero]
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ)<1/2))]
  rw [Real.zero_rpow (by norm_num),sub_zero,Real.rpow_add he,Real.rpow_one]
  ring

private theorem left_cmp {e v : ℝ} (hv : v≤0) :
    height e v ≤ wedge e v ∧ wedge e v ≤ height e v+1 := by
  have p := Real.exp_pos (2*v)
  have ex : Real.exp (2*v)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have eq : 2*(e-W v)=2*(e+v)-Real.exp (2*v) := by unfold W; ring
  unfold height wedge
  rw [eq]
  refine ⟨Real.sqrt_le_sqrt (by linarith),Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  let a := 2*(e+v)-Real.exp (2*v)
  have h : a≤(Real.sqrt a)^2 := (Real.sqrt_le_iff.mp (le_rfl : Real.sqrt a≤Real.sqrt a)).2
  have s := Real.sqrt_nonneg a
  change 2*(e+v)≤(Real.sqrt a+1)^2
  dsimp only [a] at h s ⊢
  nlinarith only [h,s,ex]

private theorem well_pos (v : ℝ) (hv : 0≤v) : (1+v^2)/2≤W v := by
  have s := sq_le_sq' (show -Real.exp v≤v+1 by linarith [Real.exp_pos v]) (Real.add_one_le_exp v)
  rw [show (Real.exp v)^2=Real.exp (2*v) by rw [sq,←Real.exp_add]; congr 1; ring] at s
  unfold W; linarith only [s]

private theorem norm_bound (e : ℝ) (he : 1≤e) :
    |Real.pi*J e-(2*Real.sqrt 2/3)*e*Real.sqrt e| ≤ 2*e := by
  let u := Real.sqrt (2*e)
  let r := radius e
  have ep : 0<e := by linarith
  have ur : u≤r := by
    dsimp [u,r,radius]; rw [abs_of_pos ep]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg e]⟩
  have up : 0≤u := Real.sqrt_nonneg _
  have us : u^2=2*e := Real.sq_sqrt (by positivity)
  have er : e≤r := by dsimp [r,radius]; rw [abs_of_pos ep]; linarith
  have hc : Continuous (height e) := by unfold height W; fun_prop
  have wc : Continuous (wedge e) := by unfold wedge; fun_prop
  have outside {a b : ℝ} (ab : a≤b) (z : ∀ v∈Icc a b, height e v=0) :
      (∫ v in a..b,height e v)=0 := by
    simpa using intervalIntegral.integral_congr (g:=fun _ : ℝ => (0:ℝ)) (by intro v hv; exact z v ((uIcc_of_le ab) ▸ hv))
  have left := outside (neg_le_neg er) (by
    intro v hv; apply Real.sqrt_eq_zero_of_nonpos
    have := Real.exp_pos (2*v); dsimp [W]; linarith only [hv.2,this])
  have right := outside ur (by
    intro v hv; apply Real.sqrt_eq_zero_of_nonpos
    have sq := pow_le_pow_left₀ up hv.1 2
    linarith only [well_pos v (up.trans hv.1),sq,us])
  have splitLeft :=  intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hc.intervalIntegrable (-r) (-e)) (hc.intervalIntegrable (-e) 0)
  rw [left,zero_add] at splitLeft
  have end' := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hc.intervalIntegrable 0 u) (hc.intervalIntegrable u r)
  rw [right,add_zero] at end'
  have all := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hc.intervalIntegrable (-r) 0) (hc.intervalIntegrable 0 r)
  rw [←splitLeft,←end'] at all
  have middle := intervalIntegral.integral_mono_on (μ:=volume) (show -e≤0 by linarith)
    (hc.intervalIntegrable _ _) (wc.intervalIntegrable _ _) (fun v hv => (left_cmp (e:=e) hv.2).1)
  have middle' := intervalIntegral.integral_mono_on (μ:=volume) (show -e≤0 by linarith) (wc.intervalIntegrable _ _)
    ((hc.add continuous_const).intervalIntegrable _ _) (fun v hv => (left_cmp (e:=e) hv.2).2)
  simp only [Pi.add_apply] at middle'
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)] at middle'
  simp only [intervalIntegral.integral_const,sub_neg_eq_add,zero_add,smul_eq_mul,mul_one] at middle'
  have pos : 0 ≤ ∫ v in 0..u, height e v := intervalIntegral.integral_nonneg (μ:=volume) up (fun v _ => Real.sqrt_nonneg (2*(e-W v)))
  have cap := intervalIntegral.integral_mono_on (μ:=volume) up (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (fun v hv => (show height e v≤u from
      Real.sqrt_le_sqrt (by linarith only [well_pos v hv.1,sq_nonneg v])))
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,←sq,us] at cap
  have ident : Real.pi*J e=∫ v in -r..r,height e v := by
    unfold J; field_simp [Real.pi_ne_zero]; rfl
  rw [ident,←all,←triangle ep]
  exact abs_le.mpr ⟨by linarith only [middle',pos,ep],by linarith only [middle,cap]⟩

private def lead := 2*Real.sqrt 2/3

private theorem universal_limit :
    Tendsto (fun e : ℝ => Real.pi*J e/(e*Real.sqrt e)) atTop (𝓝 lead) := by
  let f (e : ℝ) := Real.pi*J e/(e*Real.sqrt e)
  have lim : Tendsto (fun e : ℝ => f e-lead) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun e : ℝ => 2/Real.sqrt e) _ (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with e he
    have ep : 0<e := by linarith
    have sp : 0<Real.sqrt e := Real.sqrt_pos.mpr ep
    have id : f e-lead=(Real.pi*J e-lead*e*Real.sqrt e)/(e*Real.sqrt e) := by
      unfold f; field_simp
    rw [Real.norm_eq_abs,id,abs_div,abs_of_pos (mul_pos ep sp),div_le_div_iff₀ (mul_pos ep sp) sp]
    exact (mul_le_mul_of_nonneg_right (norm_bound e he) sp.le).trans_eq (by ring)
  simpa only [sub_add_cancel,zero_add] using lim.add_const lead

theorem large_area : LargeAreaStatement := by
  refine ⟨norm_bound,?_⟩
  intro b d hb hd
  let E (H : ℝ) := H/b+R3.Action.center b d
  let c := R3.Action.center b d
  have big : Tendsto E atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (b*(n-c))] with H hH
    dsimp [E]
    linarith only [(le_div_iff₀ hb).mpr (show (n-c)*b≤H by linarith only [hH])]
  have frac : Tendsto (fun H : ℝ => E H/H) atTop (𝓝 (1/b)) := by
    have lim := (tendsto_const_nhds (x:=1/b)).add
      ((tendsto_const_nhds (x:=c)).div_atTop (tendsto_id (α:=ℝ) (x:=atTop)))
    apply (show Tendsto _ _ (𝓝 (1/b)) by simpa using lim).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
    dsimp [E,c]; field_simp
  have core := universal_limit.comp big
  have s := Real.continuous_sqrt.continuousAt.tendsto.comp frac
  have product := (((core.const_mul (Real.sqrt b)).mul frac).mul s).div_const Real.pi
  have num : Real.sqrt b*lead*(1/b)*Real.sqrt (1/b)/Real.pi = 2*Real.sqrt 2/(3*Real.pi*b) := by
    rw [Real.sqrt_div zero_le_one,Real.sqrt_one]
    dsimp [lead]; field_simp [(Real.sqrt_pos.mpr hb).ne']
  rw [←num]
  apply product.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),big.eventually (eventually_gt_atTop (0:ℝ))] with H hH hE
  change Real.sqrt b*(Real.pi*J (E H)/(E H*Real.sqrt (E H)))*(E H/H)*Real.sqrt (E H/H)/Real.pi=_
  rw [(scaling b d hb hd).2.2,Real.sqrt_div hE.le]
  change _=Real.sqrt b*J (E H)/(H*Real.sqrt H)
  field_simp [(Real.sqrt_pos.mpr hH).ne',(Real.sqrt_pos.mpr hE).ne',Real.pi_ne_zero]

example : type_of% large_area = LargeAreaStatement := rfl
#print axioms large_area

end EoS.R4

module

public import EoS.R4ExitStatement
public import EoS.Confinement

@[expose] public section
noncomputable section
namespace EoS.R4.Exit

def gap (z : ℝ) := z-Real.log (1+z)
def pot (ε q : ℝ) := q-2*ε-2*ε*Real.log (q/(2*ε))
def normal (y : ℝ) := y^2+gap (2*y)/2
def en (ε q y : ℝ) := pot ε q + normal y
def virial (ε q y : ℝ) := (1+y/1024)*pot ε q + normal y

theorem gap_bounds {z : ℝ} (hz : 0<1+z) :
    0≤gap z ∧ gap z*(1+z)≤z^2 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at h
  have h' := mul_le_mul_of_nonneg_right h hz.le
  rw [sub_mul,inv_mul_cancel₀ hz.ne',one_mul] at h'
  unfold gap
  constructor <;> linarith [Real.log_le_sub_one_of_pos hz]

theorem gap_lower {z : ℝ} (hz : 0<1+z) (hz' : z≤1) : z^2≤16*gap z := by
  let r := Real.sqrt (1+z)
  have hr : 0<r := Real.sqrt_pos.mpr hz
  have hs : r^2=1+z := Real.sq_sqrt hz.le
  have hl := Real.log_le_sub_one_of_pos hr
  have hlog : Real.log (1+z)=2*Real.log r := by rw [←hs,Real.log_pow]; norm_num
  have hr' : r ≤ 2 := by nlinarith
  have hprod : z=(r-1)*(r+1) := by nlinarith
  unfold gap
  rw [hlog]
  have h2 : (r+1)^2≤16 := by nlinarith [mul_nonneg (show 0≤2-r by linarith) (show 0≤r+4 by linarith)]
  have hh := mul_le_mul_of_nonneg_left h2 (sq_nonneg (r-1))
  rw [←mul_pow,←hprod] at hh
  nlinarith

theorem pot_bounds {ε q : ℝ} (he : 0<ε) (hq : 0<q) :
    0≤pot ε q ∧ q*pot ε q≤(q-2*ε)^2 ∧ q≤2*pot ε q+8*ε := by
  have h := Real.log_le_sub_one_of_pos (show 0<q/(2*ε) by positivity)
  have h' := Real.log_le_sub_one_of_pos (show 0<2*ε/q by positivity)
  have h'' := Real.log_le_sub_one_of_pos (show 0<(q/(2*ε))/2 by positivity)
  rw [←inv_div,Real.log_inv] at h'
  rw [Real.log_div (by positivity) (by norm_num)] at h''
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have m := mul_le_mul_of_nonneg_right h (show 0≤2*ε by positivity)
  have n := mul_le_mul_of_nonneg_right h' hq.le
  have v := mul_le_mul_of_nonneg_right h'' (show 0≤2*ε by positivity)
  field_simp [he.ne',hq.ne'] at m n v
  unfold pot
  constructor
  · nlinarith only [m]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left n he.le]
  · nlinarith [mul_le_mul_of_nonneg_left h2 he.le]

theorem normal_bounds {y : ℝ} (hy : |y|≤1/4) : y^2≤normal y ∧ normal y≤5*y^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  obtain ⟨h,h'⟩ := gap_bounds (show 0<1+2*y by linarith)
  unfold normal
  constructor <;> nlinarith [mul_nonneg h (show 0≤1+2*y-1/2 by linarith)]

theorem log_update {ε q Q y Y : ℝ} (he : 0<ε) (hq : 0<q)
    (hy : |y|≤1/4) (hY : |Y|≤1/4)
    (hQ : Q=q*(1+y+y^2)^2) (hd : Y=y+(1+2*y)*(ε-q/2)) :
    let a := y+y^2
    let s := q-2*ε
    pot ε Q-pot ε q=2*s*a+q*a^2+4*ε*gap a ∧
    en ε Q Y-en ε q y=q*a^2+4*ε*gap a+(Y-y)^2+gap (-s)/2 := by
  obtain ⟨lo,hi⟩ := abs_le.mp hy
  obtain ⟨Lo,Hi⟩ := abs_le.mp hY
  have hr := Confinement.multiplier_pos y
  have hypos : 0<1+2*y := by linarith
  have hfac : 1+2*Y=(1+2*y)*(1+(-(q-2*ε))) := by rw [hd]; ring
  have hv : 0<1+(-(q-2*ε)) := pos_of_mul_pos_right (hfac ▸ (by linarith : 0<1+2*Y)) hypos.le
  have u : Real.log (Q/(2*ε))=Real.log (q/(2*ε))+2*Real.log (1+(y+y^2)) := by
    rw [hQ,show q*(1+y+y^2)^2/(2*ε)=(q/(2*ε))*(1+y+y^2)^2 by ring,
      Real.log_mul (by positivity) (by positivity),Real.log_pow]
    simp [add_assoc]
  have v : Real.log (1+2*Y)=Real.log (1+2*y)+Real.log (1+(-(q-2*ε))) := by
    rw [hfac,Real.log_mul hypos.ne' hv.ne']
  dsimp only
  constructor
  · unfold pot gap
    rw [u,hQ]
    ring
  · unfold en normal pot gap
    rw [u,v,hQ,hd]
    ring

/-- Two inequalities for one step that stays in the physical quarter-tube. -/
theorem tube_step {ε q Q y Y : ℝ} (he : 0<ε) (hq : 0<q)
    (hy : |y|≤1/4) (hY : |Y|≤1/4)
    (hQ : Q=q*(1+y+y^2)^2) (hd : Y=y+(1+2*y)*(ε-q/2)) :
    en ε Q Y+ε ≤ (en ε q y+ε)*(1+256*(q+ε)) ∧
    virial ε q y*(1+ε/32768) ≤ virial ε Q Y := by
  let a := y+y^2
  let s := q-2*ε
  let A := q*a^2+4*ε*gap a
  have ha : a=y*(1+y) := by dsimp [a]; ring
  obtain ⟨yl,yu⟩ := abs_le.mp hy
  obtain ⟨Yl,Yu⟩ := abs_le.mp hY
  have ya : |a|≤2*|y| := by
    rw [ha,abs_mul,abs_of_nonneg (by linarith : 0≤1+y)]
    nlinarith [mul_nonneg (abs_nonneg y) (show 0≤1-y by linarith)]
  have ay : |y|≤2*|a| := by
    rw [ha,abs_mul,abs_of_nonneg (by linarith : 0≤1+y)]
    nlinarith [mul_nonneg (abs_nonneg y) (show 0≤1+2*y by linarith)]
  have hac : |a|≤1/2 := by linarith
  have hal := (abs_le.mp hac).1
  have hau := (abs_le.mp hac).2
  have ypos : 0<1+a := by linarith
  obtain ⟨g0,g1⟩ := gap_bounds ypos
  have gup : gap a≤2*a^2 := by nlinarith [mul_nonneg g0 (show 0≤1+a-1/2 by linarith)]
  have glo := gap_lower ypos (by linarith)
  have deltaY : Y-y= -(1+2*y)*s/2 := by rw [hd]; dsimp [s]; ring
  have f : (1+2*y)*(1-s)=1+2*Y := by rw [hd]; dsimp [s]; ring
  have fpos : 0<1-s := pos_of_mul_pos_right (f ▸ (by linarith : 0<1+2*Y)) (by linarith)
  have fbound : 1/3≤1-s := by nlinarith [mul_nonneg (show 0≤3/2-(1+2*y) by linarith) fpos.le]
  obtain ⟨s0,s1⟩ := gap_bounds (show 0<1+(-s) by linarith)
  have sup : gap (-s)≤3*s^2 := by nlinarith [mul_nonneg s0 (show 0≤1+(-s)-1/3 by linarith)]
  have absD : |Y-y|=(1+2*y)*|s|/2 := by rw [deltaY,abs_div,abs_mul,abs_neg,abs_of_nonneg (by linarith : 0≤1+2*y)]; norm_num
  have dl : |s|/4≤|Y-y| := by rw [absD]; nlinarith [mul_nonneg (abs_nonneg s) (show 0≤1+2*y-1/2 by linarith)]
  have du : |Y-y|≤|s| := by rw [absD]; nlinarith [mul_nonneg (abs_nonneg s) (show 0≤2-(1+2*y) by linarith)]
  have d2l : s^2/16≤(Y-y)^2 := by nlinarith only [sq_le_sq' (by linarith [abs_nonneg (Y-y),abs_nonneg s] : -|Y-y| ≤ |s|/4) dl,sq_abs s,sq_abs (Y-y)]
  have d2u : (Y-y)^2≤s^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (Y-y)) du 2
  have sqya : a^2≤4*y^2 := by nlinarith only [pow_le_pow_left₀ (abs_nonneg a) ya 2,sq_abs y,sq_abs a]
  have sqay : y^2≤4*a^2 := by nlinarith only [pow_le_pow_left₀ (abs_nonneg y) ay 2,sq_abs y,sq_abs a]
  obtain ⟨p0,pq,qp⟩ := pot_bounds he hq
  obtain ⟨nlo,nhi⟩ := normal_bounds hy
  obtain ⟨pstep,estep⟩ := log_update he hq hy hY hQ hd
  change pot ε Q-pot ε q=2*s*a+q*a^2+4*ε*gap a at pstep
  change en ε Q Y-en ε q y=A+(Y-y)^2+gap (-s)/2 at estep
  have A0 : 0≤A := by dsimp [A]; positivity
  have esq : ε*a^2≤4*A := by dsimp [A]; nlinarith only [mul_le_mul_of_nonneg_left glo he.le,mul_nonneg hq.le (sq_nonneg a)]
  have qsq : q*a^2≤A := by dsimp [A]; linarith only [mul_nonneg he.le g0]
  have Aup : A≤32*(q+ε)*y^2 := by
    dsimp [A]; nlinarith only [mul_le_mul_of_nonneg_left gup he.le,
      mul_le_mul_of_nonneg_left sqya he.le,mul_le_mul_of_nonneg_left sqya hq.le,mul_nonneg hq.le (sq_nonneg y)]
  have sabs : |s|≤q+2*ε := abs_le.mpr (by dsimp [s]; constructor <;> linarith)
  have sqs : s^2≤20*(q+ε)*(pot ε q+ε) := by
    have hg : |s|≤10*(pot ε q+ε) := by linarith
    have h := mul_le_mul sabs hg (abs_nonneg s) (show 0≤q+2*ε by linarith)
    rw [←sq,sq_abs] at h
    nlinarith only [h,mul_nonneg hq.le (by linarith : 0≤pot ε q+ε)]
  constructor
  · unfold en at *
    nlinarith only [estep,Aup,sup,d2u,sqs,mul_le_mul_of_nonneg_left nlo (show 0≤q+ε by linarith),
      mul_nonneg (show 0≤q+ε by linarith) (by linarith [sq_nonneg y] : 0≤normal y),
      mul_nonneg (show 0≤q+ε by linarith) (by linarith : 0≤pot ε q+ε)]
  · have cross : |Y*(2*s*a)| ≤ 64*A+s^2 := by
      have hy' : |Y| ≤ |y|+|Y-y| := by simpa using abs_add_le y (Y-y)
      have h := mul_le_mul_of_nonneg_right hy' (show 0≤2*|s| *|a| by positivity)
      have h1 := mul_le_mul_of_nonneg_right ay (show 0≤2*|s| *|a| by positivity)
      have h2 := mul_le_mul_of_nonneg_right du (show 0≤2*|s| *|a| by positivity)
      have h3 := mul_le_mul_of_nonneg_right hac (sq_nonneg s)
      have h4 := mul_le_mul_of_nonneg_right sabs (sq_nonneg a)
      rw [abs_mul,abs_mul,abs_mul,(abs_of_pos (by norm_num : (0:ℝ)<2))]
      nlinarith only [A0,h,h1,h2,h3,h4,esq,qsq,sq_abs a,sq_abs s,
        show |s| *|a| *|a|=|s| *a^2 by rw [mul_assoc,←sq,sq_abs],
        show |s| *(2*|s| *|a|)=2*s^2*|a| by rw [show |s| *(2*|s| *|a|)=2*|s|^2*|a| by ring,sq_abs]]
    have cross' : -(64*A+s^2) ≤ Y*(2*s*a) := (abs_le.mp cross).1
    have hYprod := mul_le_mul_of_nonneg_right Yl A0
    have gain : ε*pot ε q/2 - s^2 ≤ (Y-y)*pot ε q := by
      rw [hd]
      nlinarith only [mul_nonneg (show 0≤1+2*y-1/2 by linarith) (mul_nonneg he.le p0),
        mul_nonneg (show 0≤2-(1+2*y) by linarith) (mul_nonneg hq.le p0),pq,
        show (q-2*ε)^2=s^2 by rfl]
    have wdiff : virial ε Q Y-virial ε q y =
        en ε Q Y-en ε q y + ((Y-y)*pot ε q + Y*(2*s*a+A))/1024 := by
      unfold virial en
      dsimp [A]
      linear_combination Y/1024 * pstep
    have absorb : ε*virial ε q y ≤ 2*ε*pot ε q+80*A := by
      unfold virial
      nlinarith only [mul_nonneg (show 0≤1-y/1024 by linarith) (mul_nonneg he.le p0),
        mul_le_mul_of_nonneg_left nhi he.le,mul_le_mul_of_nonneg_left sqay he.le,esq]
    nlinarith only [wdiff,estep,d2l,s0,cross',hYprod,gain,absorb,A0,sq_nonneg s,mul_nonneg he.le p0]

end EoS.R4.Exit

module

public import EoS.R4ExitEnergy

@[expose] public section
noncomputable section
namespace EoS.R4.Exit

def orbit (ε : ℝ) (i : ℕ) := Confinement.orbit ε (Real.sqrt ε,0) i
def q (ε : ℝ) (i : ℕ) := (orbit ε i).1^2
def y (ε : ℝ) (i : ℕ) := (orbit ε i).2

theorem update (ε : ℝ) (i : ℕ) :
    q ε (i+1)=q ε i*(1+y ε i+(y ε i)^2)^2 ∧
    y ε (i+1)=y ε i+(1+2*y ε i)*(ε-q ε i/2) :=
  Confinement.squared_update ε (orbit ε i)

theorem qpos {ε : ℝ} (he : 0<ε) (i : ℕ) : 0<q ε i := by
  induction i with
  | zero => exact sq_pos_of_pos (Real.sqrt_pos.mpr he)
  | succ i ih => rw [(update ε i).1]; exact mul_pos ih (sq_pos_of_pos (Confinement.multiplier_pos _))

def seed := 2*Real.log 2-1

theorem seed_pos : 0<seed := by
  have h := Real.log_lt_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num) (by norm_num)
  rw [Real.log_inv] at h
  norm_num at h
  unfold seed
  linarith

theorem init {ε : ℝ} (he : 0<ε) :
    en ε (q ε 0) (y ε 0)=ε*seed ∧ virial ε (q ε 0) (y ε 0)=ε*seed := by
  have hq : q ε 0=ε := Real.sq_sqrt he.le
  have gy : y ε 0=0 := rfl
  have r : ε/(2*ε)=2⁻¹ := by field_simp
  rw [hq,gy]
  simp [en,virial,normal,pot,gap,seed,r,Real.log_inv]; ring

private theorem seq_bounds {ε : ℝ} (he : 0<ε) (htiny : ε≤1/4) (n : ℕ)
    (tube : ∀ i≤n, |y ε i|≤1/4) :
    en ε (q ε n) (y ε n)+ε ≤ 2*ε*Real.exp (256*(7*(n:ℝ)*ε-4*y ε n)) ∧
    ε*seed*Real.exp ((n:ℝ)*ε/65536) ≤ virial ε (q ε n) (y ε n) := by
  induction n with
  | zero =>
    rw [(init he).1,(init he).2]
    have gy : y ε 0=0 := rfl
    simp [gy]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    dsimp [seed]; nlinarith only [mul_le_mul_of_nonneg_left h he.le]
  | succ n ih =>
    have prev := tube n (by omega)
    have next := tube (n+1) le_rfl
    obtain ⟨le,ge⟩ := ih (fun i hi => tube i (by omega))
    obtain ⟨hu,hl⟩ := tube_step he (qpos he n) prev next (update ε n).1 (update ε n).2
    have yl := (abs_le.mp prev).1
    have yu := (abs_le.mp prev).2
    have speed : q ε n+ε ≤ 7*ε-4*(y ε (n+1)-y ε n) := by
      rw [(update ε n).2]
      nlinarith only [mul_nonneg (qpos he n).le (show 0≤1+2*y ε n-1/2 by linarith),
        mul_nonneg he.le (show 0≤3/2-(1+2*y ε n) by linarith)]
    have expup : 1+256*(q ε n+ε) ≤ Real.exp (256*(7*ε-4*(y ε (n+1)-y ε n))) := by
      apply le_trans _ (Real.add_one_le_exp _)
      linarith
    have expsmall : Real.exp (ε/65536) ≤ 1+ε/32768 := by
      have hh := (gap_bounds (show 0<1+ε/32768 by positivity)).2
      have hlog : ε/65536 ≤ Real.log (1+ε/32768) := by
        by_contra! h
        have v := mul_lt_mul_of_pos_right h (show 0<1+ε/32768 by positivity)
        unfold gap at hh
        nlinarith only [v,hh,mul_nonneg he.le (show 0≤1-ε by linarith)]
      exact (Real.le_log_iff_exp_le (by positivity)).mp hlog
    constructor
    · apply hu.trans
      have hh := mul_le_mul le expup (show 0≤1+256*(q ε n+ε) by positivity [qpos he n]) (by positivity)
      apply hh.trans_eq
      rw [mul_assoc,←Real.exp_add,Nat.cast_succ]; congr 2; ring
    · have hpos : 0≤ε*seed*Real.exp ((n:ℝ)*ε/65536) := by positivity [seed_pos]
      have hh := mul_le_mul ge expsmall (Real.exp_pos _).le (hpos.trans ge)
      apply le_trans _ (hh.trans hl)
      rw [mul_assoc (ε*seed),←Real.exp_add,Nat.cast_succ]
      apply le_of_eq; congr 2; ring

/-- Last-step information when the successor has left the tube. -/
theorem before_exit {ε : ℝ} (he : 0<ε) (n : ℕ)
    (prev : |y ε n|≤1/4) (out : 1/4 < |y ε (n+1)|) :
    1/4096 ≤ en ε (q ε n) (y ε n)+ε := by
  by_contra! small
  unfold en at small
  obtain ⟨p0,_,qp⟩ := pot_bounds he (qpos he n)
  have nb := (normal_bounds prev).1
  have yb : |y ε n|≤1/16 := by nlinarith only [small,p0,nb,he,sq_abs (y ε n),sq_nonneg (|y ε n|-1/16)]
  have qbound : q ε n/2+ε ≤ 1/64 := by linarith [sq_nonneg (y ε n)]
  have a : |1+2*y ε n|≤2 := abs_le.mpr (by obtain ⟨l,u⟩ := abs_le.mp prev; constructor <;> linarith)
  have b : |ε-q ε n/2|≤1/64 := abs_le.mpr (by constructor <;> linarith [qpos he n])
  have hb := mul_le_mul a b (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
  have ht := abs_add_le (y ε n) ((1+2*y ε n)*(ε-q ε n/2))
  rw [abs_mul,←(update ε n).2] at ht
  linarith

theorem cap {ε : ℝ} (he : 0<ε) (htiny : ε≤1/4) (n : ℕ)
    (tube : ∀ i≤n, |y ε i|≤1/4) :
    virial ε (q ε n) (y ε n) ≤ 50*(1+n*ε) := by
  have qcap : q ε n ≤ 10 := by
    cases n with
    | zero => rw [show q ε 0=ε from Real.sq_sqrt he.le]; linarith
    | succ i =>
      have yi := abs_le.mp (tube i (by omega))
      have Yn := abs_le.mp (tube (i+1) le_rfl)
      have hd := (update ε i).2
      have prev : q ε i ≤ 4 := by
        nlinarith only [hd,yi.2,Yn.1,mul_nonneg (qpos he i).le (show 0≤1+2*y ε i-1/2 by linarith),
          mul_nonneg he.le (show 0≤3/2-(1+2*y ε i) by linarith),htiny]
      have r : 1+y ε i+(y ε i)^2 ≤ 3/2 := by nlinarith only [yi.2,mul_nonneg (sub_nonneg.mpr yi.2) (sub_nonneg.mpr yi.1)]
      have hh := mul_le_mul prev (pow_le_pow_left₀ (Confinement.multiplier_pos _).le r 2) (sq_nonneg _) (by norm_num : (0:ℝ)≤4)
      rw [(update ε i).1]; linarith only [hh]
  have logq (j : ℕ) : -2*(j:ℝ)-Real.log 2 ≤ Real.log (q ε j/(2*ε)) := by
    induction j with
    | zero =>
      rw [show q ε 0=ε from Real.sq_sqrt he.le,show ε/(2*ε)=2⁻¹ by field_simp,Real.log_inv]; simp
    | succ j ih =>
      let r := 1+y ε j+(y ε j)^2
      have hr : 3/4≤r := by dsimp [r]; nlinarith only [sq_nonneg (y ε j+1/2)]
      have hp : 0<r := by linarith
      have l : -1 ≤ Real.log r := by
        have b := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
        rw [Real.log_inv] at b
        have bound : r⁻¹≤2 := (inv_le_comm₀ hp (by norm_num : (0:ℝ)<2)).mpr (by norm_num; linarith)
        linarith
      have eqn : q ε (j+1)/(2*ε)= (q ε j/(2*ε))*r^2 := by rw [(update ε j).1]; dsimp [r]; ring
      rw [eqn,Real.log_mul (by positivity [qpos he j]) (by positivity),Real.log_pow,Nat.cast_succ]
      norm_num
      linarith
  obtain ⟨yl,yu⟩ := abs_le.mp (tube n le_rfl)
  have nn := (normal_bounds (tube n le_rfl)).2
  have ysq : (y ε n)^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr yu) (sub_nonneg.mpr yl)]
  have l2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have P : pot ε (q ε n) ≤ 10+4*(n:ℝ)*ε := by
    dsimp [pot]
    nlinarith only [qcap,mul_le_mul_of_nonneg_left (logq n) he.le,mul_le_mul_of_nonneg_left l2 he.le]
  unfold virial
  nlinarith only [P,nn,ysq,mul_nonneg (show 0≤1-(y ε n)/1024 by linarith) (pot_bounds he (qpos he n)).1,
    mul_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) he.le]

theorem lifetime : LifetimeStatement := by
  classical
  let R := 50*131073/seed
  have Rpos : 0<R := by dsimp [R]; positivity [seed_pos]
  let D := 10000+|Real.log R|
  have Dpos : 10000≤D := by dsimp [D]; linarith [abs_nonneg (Real.log R)]
  refine ⟨1/4096,1000000,min (1/4) (Real.exp (-D)),by norm_num,by norm_num,lt_min (by norm_num) (Real.exp_pos _),?_⟩
  intro ε he hs
  have tiny := hs.trans (min_le_left _ _)
  have lx : Real.log ε ≤ -D := (Real.log_le_iff_le_exp he).mpr (hs.trans (min_le_right _ _))
  have L : Real.log (1/ε) = -Real.log ε := by rw [one_div,Real.log_inv]
  have exits : ∃ k : ℕ, 1/4 < |y ε k| := by
    obtain ⟨k,_,h⟩ := Confinement.natural_scale_exits he (by linarith : ε<1/2) 0
    exact ⟨k,h⟩
  let k := Nat.find exits
  have out := Nat.find_spec exits
  change 1/4 < |y ε k| at out
  have first (j : ℕ) (hj : j<k) : |y ε j|≤1/4 := le_of_not_gt (Nat.find_min exits hj)
  have kp : k≠0 := by intro h; rw [h,show y ε 0=0 from rfl,abs_zero] at out; linarith
  obtain ⟨n,kn⟩ := Nat.exists_eq_succ_of_ne_zero kp
  have tube (j : ℕ) (hj : j≤n) := first j (by omega)
  have time : (k:ℝ)*ε=(n:ℝ)*ε+ε := by rw [kn,Nat.cast_succ]; ring
  obtain ⟨eu,vu⟩ := seq_bounds he tiny n tube
  have prev := tube n le_rfl
  have el := before_exit he n prev (by simpa only [kn] using out)
  have vs := cap he tiny n tube
  have arg : 256*(7*(n:ℝ)*ε-4*y ε n)≤1792*((n:ℝ)*ε)+256 := by linarith [(abs_le.mp prev).1]
  have ee : 1 ≤ (8192*ε)*Real.exp (1792*((n:ℝ)*ε)+256) := by
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr arg) (show 0≤2*ε by positivity)
    linarith only [el,eu,h]
  have lp := Real.log_le_log (by norm_num : (0:ℝ)<1) ee
  rw [Real.log_one,Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) he.ne',Real.log_exp] at lp
  have l8192 : Real.log (8192:ℝ) ≤ 13 := by
    rw [show (8192:ℝ)=2^13 by norm_num,Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ts : 0 ≤ (n:ℝ)*ε := by positivity
  let t := (n:ℝ)*ε
  have ex := Real.add_one_le_exp (t/131072)
  have ex1 := Real.one_le_exp (show 0≤t/131072 by positivity)
  have vc : (ε*seed*Real.exp (t/131072))*Real.exp (t/131072) ≤
      (50*131073)*Real.exp (t/131072) := by
    rw [mul_assoc (ε*seed),←Real.exp_add,show t/131072+t/131072=t/65536 by ring]
    change ε*seed*Real.exp (t/65536) ≤ virial ε (q ε n) (y ε n) at vu
    change virial ε (q ε n) (y ε n) ≤ 50*(1+t) at vs
    linarith only [vu,vs,ex,ex1]
  have cv := (mul_le_mul_iff_left₀ (Real.exp_pos _)).mp vc
  have ef : Real.exp (t/131072) ≤ R/ε := (le_div_iff₀ he).mpr ((le_div_iff₀ seed_pos).mpr (by linarith only [cv]))
  have lg := (Real.le_log_iff_exp_le (by positivity : 0<R/ε)).mpr ef
  rw [Real.log_div Rpos.ne' he.ne'] at lg
  refine ⟨k,⟨out,first⟩,?_,?_⟩
  · rw [time,L]; linarith only [lx,Dpos,lp,l8192,he,ts]
  · rw [time,L]; change t+ε ≤ _; dsimp [D] at lx
    linarith only [lx,tiny,lg,le_abs_self (Real.log R),abs_nonneg (Real.log R)]

theorem lifetime_lower : LowerStatement := by
  obtain ⟨a,b,μ,ha,_,hm,h⟩ := lifetime
  refine ⟨a,μ,ha,hm,?_⟩
  intro ε he hh
  obtain ⟨k,hk,hl,_⟩ := h ε he hh
  exact ⟨k,hk,hl⟩

theorem lifetime_upper : UpperStatement := by
  obtain ⟨a,b,μ,_,hb,hm,h⟩ := lifetime
  refine ⟨b,μ,hb,hm,?_⟩
  intro ε he hh
  obtain ⟨k,hk,_,hu⟩ := h ε he hh
  exact ⟨k,hk,hu⟩

end EoS.R4.Exit

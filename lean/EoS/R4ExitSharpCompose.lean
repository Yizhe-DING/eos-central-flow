module

public import EoS.R4ExitCrossing
public import EoS.R4ExitSharpStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Exit

/-- Two comparison energies on the band between the microscopic and macroscopic levels. -/
def SharpBand : Prop := ∀ h : ℝ, 0<h → ∃ N R : ℝ, 1≤N ∧ 0<R ∧ R≤1/32768 ∧
  ∃ F G : ℝ → ℝ → ℝ → ℝ,
  (∀ ε q y, 0<ε → 0<q → |y|≤1/4 → ε≤en ε q y → en ε q y≤2*R →
    en ε q y/2≤F ε q y ∧ F ε q y≤2*en ε q y ∧ en ε q y/2≤G ε q y ∧ G ε q y≤2*en ε q y) ∧
  (∀ ε q y Q Y, 0<ε → 0<q → |y|≤1/4 → |Y|≤1/4 →
    Q=q*(1+y+y^2)^2 → Y=y+(1+2*y)*(ε-q/2) →
    N*ε≤en ε q y → en ε q y≤R →
    (1+(4/3-h)*ε)*F ε q y≤F ε Q Y ∧ G ε Q Y≤(1+(4/3+h)*ε)*G ε q y)

private theorem time_iter (f g : ℕ → ℝ) (i j : ℕ) (hij : i≤j)
    {a b ε : ℝ}
    (stepF : ∀ l, i≤l → l<j → Real.exp (a*ε)*f l≤f (l+1))
    (stepG : ∀ l, i≤l → l<j → g (l+1)≤Real.exp (b*ε)*g l) :
    Real.exp (a*((j:ℝ)-(i:ℝ))*ε)*f i≤f j ∧
    g j≤Real.exp (b*((j:ℝ)-(i:ℝ))*ε)*g i := by
  have go (k : ℕ) (hk : i+k≤j) :
      Real.exp (a*(k:ℝ)*ε)*f i≤f (i+k) ∧ g (i+k)≤Real.exp (b*(k:ℝ)*ε)*g i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hj' : i+k<j := by omega
      obtain ⟨hl,hu⟩ := ih hj'.le
      have expS (w : ℝ) : Real.exp (w*((k+1:ℕ):ℝ)*ε)=Real.exp (w*ε)*Real.exp (w*(k:ℝ)*ε) := by
        rw [←Real.exp_add,Nat.cast_succ]; congr 1; ring
      rw [expS,expS,mul_assoc (Real.exp (a*ε)) _ (f i),mul_assoc (Real.exp (b*ε)) _ (g i)]
      exact ⟨(mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le).trans (stepF _ (by omega) hj'),
        (stepG _ (by omega) hj').trans (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)⟩
  have hv := go (j-i) (by omega)
  simpa only [Nat.cast_sub hij,Nat.add_sub_of_le hij] using hv

private theorem log_small_step {h ε : ℝ} (hp : 0<h) (hs : h≤1/4) (he : 0<ε) (eh : ε≤h/4) :
    Real.exp ((4/3-2*h)*ε) ≤ 1+(4/3-h)*ε := by
  let c := 4/3-h
  have cp : 0<c := by dsimp [c]; linarith
  have pp : 0<1+c*ε := by positivity
  have ln := Real.log_le_sub_one_of_pos (inv_pos.mpr pp)
  rw [Real.log_inv] at ln
  have m := mul_le_mul_of_nonneg_right ln pp.le
  rw [sub_mul _ 1 (1+c*ε),inv_mul_cancel₀ pp.ne',one_mul] at m
  have c2 : (c-h)*c≤4 := by dsimp [c]; nlinarith only [hp,hs,mul_nonneg hp.le (sub_nonneg.mpr hs)]
  have scale := mul_le_mul_of_nonneg_right c2 he.le
  have all : (c-h)*ε*(1+c*ε) ≤ c*ε := by
    nlinarith only [mul_le_mul_of_nonneg_right (show (c-h)*c*ε≤h by linarith only [scale,eh]) he.le]
  have target : (c-h)*ε ≤ Real.log (1+c*ε) := (mul_le_mul_iff_left₀ pp).mp (by linarith only [m,all])
  apply (Real.le_log_iff_exp_le pp).mp
  dsimp only [c] at target ⊢
  linarith only [target]

private theorem tail_log {R A h : ℝ} (r : 0<R) (a : 0<A) (p : 0<h) :
    ∃ B : ℝ, ∀ t L : ℝ, 0≤t → 0≤L → t≤A*L →
      65536*Real.log ((100/R)*(1+t)) ≤ B+h*L := by
  let d := 100/R
  let v := 65536*d*(1+A)/h
  have dp : 0<d := by dsimp [d]; positivity
  have vp : 0<v := by dsimp [v]; positivity
  refine ⟨65536*(d/v+Real.log v),?_⟩
  intro t L ht hL hcap
  have xp : 0<d*(1+t) := by positivity
  have mm := Real.log_le_sub_one_of_pos (div_pos xp vp)
  rw [Real.log_div xp.ne' vp.ne'] at mm
  have slope : 65536*d*A/v≤h := (div_le_iff₀ vp).mpr (by
    dsimp [v]; field_simp; nlinarith only [mul_nonneg dp.le p.le])
  have vv := mul_le_mul_of_nonneg_right slope hL
  have tt := mul_le_mul_of_nonneg_left hcap (show 0≤65536*d/v by positivity)
  change 65536*Real.log (d*(1+t))≤_
  ring_nf at tt vv mm ⊢
  linarith only [tt,vv,mm]

private theorem band_logs {N R h ε : ℝ} (hN : 1≤N) (hr : 0<R) (hp : 0<h)
    (ht : h≤1/4) (he : 0<ε) (eh : ε≤h/4) (er : ε≤R)
    {F G : ℝ → ℝ → ℝ → ℝ}
    (comp : ∀ ε q y, 0<ε → 0<q → |y|≤1/4 → ε≤en ε q y → en ε q y≤2*R →
      en ε q y/2≤F ε q y ∧ F ε q y≤2*en ε q y ∧ en ε q y/2≤G ε q y ∧ G ε q y≤2*en ε q y)
    (grow : ∀ ε q y Q Y, 0<ε → 0<q → |y|≤1/4 → |Y|≤1/4 →
      Q=q*(1+y+y^2)^2 → Y=y+(1+2*y)*(ε-q/2) →
      N*ε≤en ε q y → en ε q y≤R →
      (1+(4/3-h)*ε)*F ε q y≤F ε Q Y ∧ G ε Q Y≤(1+(4/3+h)*ε)*G ε q y)
    {i j n : ℕ} (hij : i≤j) (hjn : j≤n) (first : FirstExit ε (n+1))
    (il : N*ε≤en ε (q ε i) (y ε i)) (iu : en ε (q ε i) (y ε i)≤(2*N+1)*ε)
    (jl : R≤en ε (q ε j) (y ε j)) (ju : en ε (q ε j) (y ε j)≤2*R)
    (band : ∀ l : ℕ, i≤l → l<j → N*ε≤en ε (q ε l) (y ε l) ∧
      en ε (q ε l) (y ε l)<R ∧ |y ε l|≤1/4 ∧ |y ε (l+1)|≤1/4) :
    let d := ((j:ℝ)-(i:ℝ))*ε
    (4/3-2*h)*d ≤ Real.log (1/ε)+Real.log (8*R/N) ∧
    Real.log (1/ε)-Real.log (4*(2*N+1)/R)≤(4/3+h)*d := by
  dsimp only
  let f (l : ℕ) := F ε (q ε l) (y ε l)
  let g (l : ℕ) := G ε (q ε l) (y ε l)
  have qp (l : ℕ) : 0<q ε l := by
    induction l with
    | zero => exact sq_pos_of_pos (Real.sqrt_pos.mpr he)
    | succ l ih =>
      have u := (Confinement.squared_update ε (orbit ε l)).1
      change q ε (l+1)=q ε l*(1+y ε l+(y ε l)^2)^2 at u
      rw [u]; exact mul_pos ih (sq_pos_of_pos (Confinement.multiplier_pos _))
  have hrn : ε≤N*ε := by linarith only [mul_le_mul_of_nonneg_right hN he.le]
  have step (l : ℕ) (hl : i≤l) (hj : l<j) :
      Real.exp ((4/3-2*h)*ε)*f l≤f (l+1) ∧ g (l+1)≤Real.exp ((4/3+h)*ε)*g l := by
    obtain ⟨le,lt,yy,yy'⟩ := band l hl hj
    have uc := comp ε _ _ he (qp _) yy (hrn.trans le) (by linarith)
    have u := Confinement.squared_update ε (orbit ε l)
    obtain ⟨lb,ub⟩ := grow ε _ _ (q ε (l+1)) (y ε (l+1)) he (qp _) yy yy' u.1 u.2 le lt.le
    have ff : 0≤f l := by dsimp [f]; linarith only [uc.1,he,hrn,le]
    have gg : 0≤g l := by dsimp [g]; linarith only [uc.2.2.1,he,hrn,le]
    exact ⟨(mul_le_mul_of_nonneg_right (log_small_step hp ht he eh) ff).trans lb,
      ub.trans (mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp ((4/3+h)*ε)]) gg)⟩
  have cmpI := comp ε (q ε i) (y ε i) he (qp i) (first.2 i (by omega)) (hrn.trans il) (show en ε (q ε i) (y ε i)≤2*R from by
    by_cases eq : i=j
    · simpa only [eq] using ju
    · linarith only [(band i (by omega) (by omega)).2.1,hr])
  have cmpJ := comp ε (q ε j) (y ε j) he (qp j) (first.2 j (by omega)) (er.trans jl) ju
  obtain ⟨fl,gu⟩ := time_iter f g i j hij (fun l hl hj => (step l hl hj).1) (fun l hl hj => (step l hl hj).2)
  let d := ((j:ℝ)-(i:ℝ))*ε
  have lo : Real.exp ((4/3-2*h)*d)*((N/2)*ε) ≤ 4*R := by
    have fi : (N/2)*ε≤f i := by dsimp [f]; linarith only [cmpI.1,il]
    have fj : f j≤4*R := by dsimp [f]; linarith only [cmpJ.2.1,ju]
    rw [mul_assoc (4/3-2*h)] at fl
    exact (mul_le_mul_of_nonneg_left fi (Real.exp_pos _).le).trans (fl.trans fj)
  have up : R/2 ≤ Real.exp ((4/3+h)*d)*((2*(2*N+1))*ε) := by
    have gi : g i≤(2*(2*N+1))*ε := by dsimp [g]; linarith only [cmpI.2.2.2,iu]
    have gj : R/2≤g j := by dsimp [g]; linarith only [cmpJ.2.2.1,jl]
    rw [mul_assoc (4/3+h)] at gu
    exact gj.trans (gu.trans (mul_le_mul_of_nonneg_left gi (Real.exp_pos _).le))
  have np : 0<N := by linarith
  have inner : 0<2*N+1 := by positivity
  have ll := Real.log_le_log (by positivity) lo
  have uu := Real.log_le_log (by positivity) up
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_mul (by positivity) he.ne',
    Real.log_div np.ne' (by norm_num),Real.log_mul (by norm_num) hr.ne'] at ll
  rw [Real.log_div hr.ne' (by norm_num),Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by positivity) he.ne',Real.log_mul (by norm_num) inner.ne'] at uu
  have log4 : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have log8 : Real.log 8=3*Real.log 2 := by rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
  rw [one_div,Real.log_inv,Real.log_div (by positivity) np.ne',Real.log_mul (by norm_num) hr.ne',
    Real.log_div (by positivity) hr.ne',Real.log_mul (by norm_num) inner.ne']
  change (4/3-2*h)*d≤_ ∧ _≤(4/3+h)*d
  constructor <;> linarith only [ll,uu,log4,log8]

/-- Telescoping the narrow-band law absorbs both endpoint layers and yields the
sharp exit coefficient. The entry and terminal layer estimates are unconditional. -/
theorem sharp_from_band (localLaw : SharpBand) : SharpLifetimeStatement := by
  intro δ hδ
  obtain ⟨A,m₀,hA,hm₀,coarse⟩ := lifetime_upper
  let h := min (1/4) (δ/(4*A+8))
  have ap : 0<4*A+8 := by positivity
  have hp : 0<h := lt_min (by norm_num) (div_pos hδ ap)
  have ht : h≤1/4 := min_le_left _ _
  have hedge : h*(4*A+8)≤δ := (le_div_iff₀ ap).mp (min_le_right _ _)
  obtain ⟨N,R,hN,hr,hr',F,G,cmp,grow⟩ := localLaw h hp
  obtain ⟨C,m₁,hC,hm₁,edges⟩ := band_endpoints N R hN hr (by linarith)
  obtain ⟨B,hB⟩ := tail_log hr hA hp
  let U := Real.log (8*R/N)
  let V := Real.log (4*(2*N+1)/R)
  let Z := 2*(C+|B|+1)+|U|+|V|+1
  have zp : 0<Z := by dsimp [Z]; positivity
  let μ := min (min m₀ m₁) (min (min R (h/4)) (Real.exp (-(Z+1)/h)))
  have mp : 0<μ := lt_min (lt_min hm₀ hm₁) (lt_min (lt_min hr (by positivity)) (Real.exp_pos _))
  refine ⟨μ,mp,?_⟩
  intro ε he he'
  have e₀ := (he'.trans (min_le_left _ _)).trans (min_le_left m₀ m₁)
  have e₁ := (he'.trans (min_le_left _ _)).trans (min_le_right m₀ m₁)
  have sm := (he'.trans (min_le_right _ _)).trans (min_le_left _ _)
  have er : ε≤R := sm.trans (min_le_left _ _)
  have eh : ε≤h/4 := sm.trans (min_le_right _ _)
  have expcap := (he'.trans (min_le_right _ _)).trans (min_le_right _ _)
  let L := Real.log (1/ε)
  have le : Real.log ε≤ -(Z+1)/h := (Real.log_le_iff_le_exp he).mpr expcap
  have large : Z+1≤h*L := by
    have hh := (le_div_iff₀ hp).mp le
    dsimp [L]; rw [one_div,Real.log_inv]; linarith only [hh]
  have lp : 0<L := by by_contra! hL; linarith only [large,mul_nonpos_of_nonneg_of_nonpos hp.le hL,zp]
  obtain ⟨k,first,co⟩ := coarse ε he e₀
  cases k with
  | zero =>
    have e : (1:ℝ)/4 < |y ε 0| := first.1
    change (1:ℝ)/4 < |0| at e; norm_num at e
  | succ n =>
    obtain ⟨i,j,hij,hjn,entry,tail,il,iu,jl,ju,band⟩ := edges ε he e₁ n first
    obtain ⟨lo,up⟩ := band_logs hN hr hp ht he eh er cmp grow hij hjn first il iu jl ju band
    let d := ((j:ℝ)-(i:ℝ))*ε
    let t := (↑(n+1):ℝ)*ε
    change (4/3-2*h)*d≤L+U at lo
    change L-V≤(4/3+h)*d at up
    change t≤A*L at co
    have tn : (n:ℝ)*ε≤t := by dsimp [t]; rw [Nat.cast_succ]; linarith
    have oo := hB ((n:ℝ)*ε) L (by positivity) lp.le (tn.trans co)
    have remn : 0≤t-d := by
      dsimp [t,d]; rw [Nat.cast_succ]
      nlinarith only [mul_nonneg (show 0≤(n:ℝ)-(j:ℝ) by exact sub_nonneg.mpr (by exact_mod_cast hjn)) he.le,
        mul_nonneg (Nat.cast_nonneg i : 0≤(i:ℝ)) he.le,he]
    have remu : t-d≤C+B+1+h*L := by
      dsimp [t,d]; rw [Nat.cast_succ]; linarith only [tail,oo,entry,eh,ht]
    have weighted := mul_le_mul_of_nonneg_left (show d≤A*L by linarith only [remn,co]) hp.le
    have wiggle := mul_le_mul_of_nonneg_right hedge lp.le
    have excess := le_abs_self B
    have loC := le_abs_self U
    have hiC := le_abs_self V
    have lower : (3/4-δ)*L≤t := by
      dsimp only [Z] at large
      nlinarith only [up,remn,weighted,wiggle,large,hiC,abs_nonneg U,abs_nonneg B,abs_nonneg V,
        hC,mul_nonneg hp.le lp.le,mul_nonneg (mul_nonneg hp.le hA.le) lp.le]
    have upper : t≤(3/4+δ)*L := by
      dsimp only [Z] at large
      nlinarith only [lo,remu,weighted,wiggle,large,excess,loC,abs_nonneg U,abs_nonneg B,abs_nonneg V,
        hC,mul_nonneg hp.le lp.le,mul_nonneg (mul_nonneg hp.le hA.le) lp.le]
    refine ⟨n+1,first,abs_le.mpr ⟨?_,?_⟩⟩
    · change -δ≤t/L-3/4; linarith only [(le_div_iff₀ lp).mpr lower]
    · change t/L-3/4≤δ; linarith only [(div_le_iff₀ lp).mpr upper]

#print axioms sharp_from_band
end EoS.R4.Exit

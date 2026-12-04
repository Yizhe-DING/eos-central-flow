module

public import EoS.R4NoiseActionLocal
public import EoS.R4ActionPair

@[expose] public section
noncomputable section
namespace EoS.R4.NoisyAction
open EoS.R3.Action EoS.R4.Action Set MeasureTheory
open scoped ENNReal unitInterval

private theorem det_square {x d A b : ℝ} (hx : |x| ≤ A) (hd : |d| ≤ b) (h1 : b≤1) :
    (x+d)^2 ≤ x^2+(2*A+1)*b := by
  have bh : 0 ≤ b := (abs_nonneg _).trans hd
  have m : x*d ≤ A*b := (le_abs_self (x*d)).trans (by rw [abs_mul]; exact mul_le_mul hx hd (abs_nonneg _) ((abs_nonneg _).trans hx))
  have dd := mul_le_mul hd (hd.trans h1) (abs_nonneg _) bh
  rw [←sq,sq_abs,mul_one] at dd
  nlinarith only [m,dd]

private theorem kick_square {x g h A B v : ℝ} (hx : |x| ≤ A)
    (hp : |g| ≤ B*v) (hm : |h| ≤ B*v) (hs : |g+h| ≤ B*v^2) :
    (x+g)^2+(x+h)^2 ≤ 2*x^2+(2*A*B+2*B^2)*v^2 := by
  have m : x*(g+h) ≤ A*(B*v^2) := (le_abs_self (x*(g+h))).trans (by rw [abs_mul]; exact mul_le_mul hx hs (abs_nonneg _) ((abs_nonneg _).trans hx))
  have yp := sq_le_sq' (abs_le.mp hp).1 (abs_le.mp hp).2
  have ym := sq_le_sq' (abs_le.mp hm).1 (abs_le.mp hm).2
  nlinarith only [m,yp,ym]

private def bad (I₀ η : ℝ) (p : X) := p.1=0 ∨ η ≤ |oscArea p-I₀|

/-- Backward induction for an absorbing error event. Positive and negative
innovations of the same magnitude are averaged before the magnitude integral. -/
private theorem stopped {t τ I₀ η cost : ℝ} {S : X → ℝ} (nn : ∀ p, 0 ≤ S p)
    (hc : 0 ≤ cost) (outside : ∀ p, bad I₀ η p → 1 ≤ S p)
    (growth : ∀ p, ¬bad I₀ η p → ∀ u : I,
      S (update t (τ*(u:ℝ)) p)+S (update t (-(τ*(u:ℝ))) p) ≤ 2*(S p+cost)) :
    ∀ (k : ℕ) (p : X), risk t τ I₀ η k p ≤ ENNReal.ofReal (S p+(k:ℝ)*cost) := by
  intro k
  induction k with
  | zero =>
    intro p
    rw [risk]
    by_cases h : bad I₀ η p
    · unfold bad at h
      simp only [h,↓reduceIte]
      simpa using ENNReal.ofReal_le_ofReal (outside p h)
    · unfold bad at h
      simp only [h,↓reduceIte]; exact bot_le
  | succ k ih =>
    intro p
    rw [risk]
    by_cases h : bad I₀ η p
    · unfold bad at h
      simp only [h,↓reduceIte]
      exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ((outside p h).trans (le_add_of_nonneg_right (by positivity)))
    dsimp only [bad] at h
    simp only [h,↓reduceIte]
    calc
      _ ≤ ∫⁻ _ : I, ENNReal.ofReal (S p+(↑(k+1):ℝ)*cost) := by
        apply lintegral_mono
        intro u
        let q := update t (τ*(u:ℝ)) p
        let r := update t (-(τ*(u:ℝ))) p
        have hq : 0≤S q+k*cost := add_nonneg (nn _) (by positivity)
        have hr : 0≤S r+k*cost := add_nonneg (nn _) (by positivity)
        apply le_trans (show (_ + _) / (2:ℝ≥0∞) ≤ (ENNReal.ofReal (S q+k*cost)+ENNReal.ofReal (S r+k*cost))/2 from by gcongr <;> apply ih)
        change _ ≤ ENNReal.ofReal (S p+(↑(k+1):ℝ)*cost)
        rw [←ENNReal.ofReal_add hq hr,←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_div_of_pos (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        push_cast
        linarith only [growth p h u]
      _ = _ := by simp

theorem weak_action_law : WeakActionLaw := by
  classical
  intro T M η hT hM hη
  obtain ⟨U,hU,seed⟩ := seed_F_bound M hM
  have u0 : 0≤U := by linarith
  obtain ⟨B,hB,coerce⟩ := area_coercive 1 (by norm_num) (U+η) (by linarith)
  let K : Set X := Icc (-Real.exp B,-B) (Real.exp B,B) ∩ {p | Real.exp (-B) ≤ |p.1|}
  have ck : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_fst.abs)
  have nzK (p : X) (hp : p∈K) : p.1≠0 := abs_pos.mp ((Real.exp_pos _).trans_le hp.2)
  have mem (p : X) (np : p.1≠0) (bound : oscArea p ≤ U+η) : p∈K := by
    obtain ⟨l,r⟩ := coerce 1 (Real.log p.1) p.2 (by norm_num) (le_refl _) bound
    have low := Real.exp_le_exp.mpr (abs_le.mp l).1
    have high := Real.exp_le_exp.mpr (abs_le.mp l).2
    rw [Real.exp_log_eq_abs np] at low high
    exact ⟨⟨⟨(abs_le.mp high).1,(abs_le.mp r).1⟩,(abs_le.mp high).2,(abs_le.mp r).2⟩,low⟩
  obtain ⟨L,hL,R,local'⟩ := noise_local K ck nzK
  have lp : 0 < L := by linarith
  let V := (2*(η+1)+1)*L + (2*(η+2)*L+2*L^2)+1
  have vp : 0<V := by dsimp [V]; positivity
  let rad := η/2
  have rp : 0<rad := by dsimp [rad]; positivity
  let H := (L^2+T*V+1)/rad^2
  have hp : 0<H := by dsimp [H]; positivity
  let m := min (1/L) (rad/L)
  have mp : 0<m := lt_min (by positivity) (div_pos rp lp)
  refine ⟨H,m^2,hp,sq_pos_of_pos mp,?_⟩
  intro ε ν E a he he' hν hνε hE hEM ha k hk
  let t := Real.sqrt ε
  have tp : 0<t := Real.sqrt_pos.mpr he
  have t2 : t^2=ε := Real.sq_sqrt he.le
  have tm : t≤m := Real.sqrt_le_iff.mpr ⟨mp.le,he'⟩
  have tl := tm.trans (min_le_left _ _)
  have lt1 : L*t ≤ 1 := by linarith only [(le_div_iff₀ lp).mp tl]
  have ltR : L*t ≤ rad := by linarith only [(le_div_iff₀ lp).mp (tm.trans (min_le_right _ _))]
  have t1 : t ≤ 1 := by nlinarith only [lt1,mul_le_mul_of_nonneg_left hL tp.le]
  have t3 : t^3 ≤ t := by nlinarith only [pow_le_one₀ tp.le t1 (n:=2),mul_le_mul_of_nonneg_right (pow_le_one₀ tp.le t1 (n:=2)) tp.le]
  let τ := ν/t
  have τp : 0≤τ := div_nonneg hν tp.le
  have τt : τ≤t := (div_le_iff₀ tp).mpr (by nlinarith only [hνε,t2])
  let start : X := (a,0)
  let I₀ := oscArea start
  have initial : |I₀| ≤ U := by
    have l : Real.log a = -E := by rw [←Real.log_abs,ha,Real.log_exp]
    simpa [I₀,start,oscArea,frame,phaseArea,l] using seed E hE hEM
  let S (p : X) := if bad I₀ η p then 1 else (J R t p-I₀)^2/rad^2
  let cost := V*(t^3+τ^2)/rad^2
  have cn : 0≤cost := by dsimp [cost]; positivity
  have nn (p : X) : 0≤S p := by dsimp [S]; split <;> positivity
  have out (p : X) (h : bad I₀ η p) : 1≤S p := by simp [S,h]
  have ingood (p : X) (good : ¬bad I₀ η p) : p∈K := by
    obtain ⟨nz,small⟩ := not_or.mp good
    have := (le_abs_self (oscArea p-I₀)).trans (le_of_not_ge small)
    apply mem p nz
    linarith [(le_abs_self I₀).trans initial]
  have growth (p : X) (good : ¬bad I₀ η p) (u : I) :
      S (update t (τ*(u:ℝ)) p)+S (update t (-(τ*(u:ℝ))) p) ≤ 2*(S p+cost) := by
    let v := τ*(u:ℝ)
    have vn : 0≤v := mul_nonneg τp u.property.1
    have vt : v≤τ := mul_le_of_le_one_right τp u.property.2
    let q := step t p
    let plus := update t v p
    let minus := update t (-v) p
    obtain ⟨close,det,law⟩ := local' t p tp.le tl (ingood p good)
    obtain ⟨n₁,n₂,a₁,a₂,g₁,g₂,g₂nd⟩ := law v vn (vt.trans τt)
    have aux (s : X) (nz : s.1≠0) (near : |J R t s-oscArea s| ≤ L*t) :
        S s ≤ (J R t s-I₀)^2/rad^2 := by
      by_cases fail : bad I₀ η s
      · simp only [S,fail,↓reduceIte]
        have e := fail.resolve_left nz
        have tri := abs_sub_le (oscArea s) (J R t s) I₀
        rw [abs_sub_comm (oscArea s) (J R t s)] at tri
        have diff : rad ≤ |J R t s-I₀| := by dsimp only [rad] at ltR ⊢; linarith only [e,tri,near,ltR]
        have sq := pow_le_pow_left₀ rp.le diff 2
        rw [sq_abs] at sq
        exact (one_le_div (sq_pos_of_pos rp)).mpr sq
      · simp [S,fail]
    have normE := (not_or.mp good).2
    let x := J R t p-I₀
    let d := J R t q-J R t p
    let gr := J R t plus-J R t q
    let gl := J R t minus-J R t q
    have xcap : |x|≤η+1 := by
      have hh := abs_sub_le (J R t p) (oscArea p) I₀
      linarith only [hh,close,lt1,le_of_not_ge normE]
    have dc : L*t^3≤1 := (mul_le_mul_of_nonneg_left t3 lp.le).trans lt1
    have e1 := det_square xcap det dc
    have mid : |J R t q-I₀| ≤ η+2 := by
      have hh := abs_sub_le (J R t q) (J R t p) I₀
      linarith only [hh,det,dc,xcap]
    have e2 := kick_square mid g₁ g₂ g₂nd
    change (J R t q-I₀+gr)^2+(J R t q-I₀+gl)^2 ≤ _ at e2
    change (x+d)^2 ≤ _ at e1
    have sign₁ : J R t q-I₀+gr=J R t plus-I₀ := by dsimp [gr]; ring
    have sign₂ : J R t q-I₀+gl=J R t minus-I₀ := by dsimp [gl]; ring
    have midval : x+d=J R t q-I₀ := by dsimp [x,d]; ring
    rw [sign₁,sign₂] at e2
    rw [midval] at e1
    have square := pow_le_pow_left₀ vn vt 2
    have hV : 2*(η+2)*L+2*L^2≤V := by dsimp [V]; linarith [mul_nonneg (show 0≤2*(η+1)+1 by positivity) lp.le]
    have hV' : (2*(η+1)+1)*L≤V := by dsimp [V]; linarith [mul_nonneg (show 0≤2*(η+2) by positivity) lp.le,sq_nonneg L]
    have all : (J R t plus-I₀)^2+(J R t minus-I₀)^2 ≤ 2*(x^2+V*(t^3+τ^2)) := by
      have g := mul_le_mul hV square (sq_nonneg v) vp.le
      nlinarith only [e1,e2,g,mul_le_mul_of_nonneg_right hV' (pow_nonneg tp.le 3),mul_nonneg vp.le (sq_nonneg τ)]
    apply le_trans (add_le_add (aux plus n₁ a₁) (aux minus n₂ a₂))
    rw [←add_div]; simp only [S,good,↓reduceIte]
    dsimp only [cost,x] at *
    rw [←add_div,←mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos rp)).mpr all
  have stop := stopped nn cn out growth k start
  have nz : a≠0 := abs_pos.mp (ha ▸ Real.exp_pos _)
  have good : ¬bad I₀ η start := by simp [bad,I₀,start,nz,not_le.mpr hη]
  have sinit := (local' t start tp.le tl (ingood start good)).1
  have smax : S start ≤ (L*t)^2/rad^2 := by
    simp only [S,good,↓reduceIte]
    exact div_le_div_of_nonneg_right (sq_le_sq' (abs_le.mp sinit).1 (abs_le.mp sinit).2) (sq_nonneg _)
  apply stop.trans (ENNReal.ofReal_le_ofReal _)
  have kk : (k:ℝ)*t^2≤T := t2 ▸ hk
  have ratio : τ^2=t^2*(ν/ε)^2 := by dsimp [τ]; rw [←t2]; field_simp
  have kt := mul_le_mul_of_nonneg_right kk tp.le
  have kr := mul_le_mul_of_nonneg_right kk (sq_nonneg (ν/ε))
  have en : t^2 ≤ t := by nlinarith only [mul_le_mul_of_nonneg_left t1 tp.le]
  have num : (L*t)^2+(k:ℝ)*V*(t^3+τ^2) ≤ (L^2+T*V+1)*(t+(ν/ε)^2) := by
    rw [ratio]
    nlinarith only [mul_le_mul_of_nonneg_left kt vp.le,mul_le_mul_of_nonneg_left kr vp.le,
      mul_le_mul_of_nonneg_left en (sq_nonneg L),mul_nonneg (sq_nonneg L) (sq_nonneg (ν/ε)),tp.le,sq_nonneg (ν/ε)]
  apply le_trans (add_le_add_left smax _)
  dsimp only [cost,H]
  rw [←mul_div_assoc,←add_div,div_mul_eq_mul_div]
  exact (div_le_div_iff_of_pos_right (sq_pos_of_pos rp)).mpr (by linarith only [num])

/-- Coordinate conjugacy includes the innovation after the original raw gradient step. -/
theorem raw_noise_step (t v : ℝ) (p : X) :
    let n := gd 2 0 0 0 (t^2) (t*p.1,t*p.2)
    (n.1+t*v,n.2) = (t*(update t v p).1,t*(update t v p).2) := by
  rw [gd_scaled]
  dsimp only [update]; norm_num; ring

/-- The nonzero seed a=1 with the strictly positive polynomial noise ε². -/
theorem weak_action_instance : ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ ε : ℝ,
    0<ε → ε≤μ → ε≤1 → ∀ k : ℕ, (k:ℝ)*ε≤1 →
      risk (Real.sqrt ε) (ε^2/Real.sqrt ε) (oscArea (1,0)) 1 k (1,0) ≤
        ENNReal.ofReal (C*(Real.sqrt ε+ε^2)) := by
  obtain ⟨C,μ,hc,hm,law⟩ := weak_action_law 1 0 1 (by norm_num) (le_refl _) (by norm_num)
  refine ⟨C,μ,hc,hm,?_⟩
  intro ε he he' h1 k hk
  have hn : ε^2 ≤ ε := by nlinarith only [mul_le_mul_of_nonneg_left h1 he.le]
  have v := law ε (ε^2) 0 1 he he' (sq_nonneg _) hn (le_refl _) (le_refl _) (by norm_num) k hk
  have eq : ε^2/ε=ε := (div_eq_iff he.ne').mpr (by ring)
  simpa only [eq] using v

#print axioms weak_action_instance
example : type_of% weak_action_law = WeakActionLaw := rfl
#print axioms weak_action_law
#print axioms raw_noise_step
end EoS.R4.NoisyAction

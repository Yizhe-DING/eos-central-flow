module

public import EoS.R4ActionPair
public import EoS.R3AverageAlgebra
public import EoS.R3AreaCoercive
public import EoS.R3QuarticBounds

@[expose] public section
noncomputable section
namespace EoS.R4.Action

open EoS.R3.Action

/-- Abstract finite-horizon propagation for positive or negative rates.
Only the signed scaled state is iterated. The area controls its compact box. -/
private theorem propagate (lam h φ ψ T M η : ℝ) (hT : 0 ≤ T) (hM : 0 ≤ M) (hη : 0 < η)
    (localLaw : LocalStatement) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ε E : ℝ, 0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M →
    ∀ p : ℕ → Phase, |(p 0).1|=Real.exp (-E) → (p 0).2=0 →
    (∀ i, p (i+1)=scaled lam h (3*φ) (4*ψ) (Real.sqrt ε) (p i)) →
    ∀ k : ℕ, (k:ℝ)*ε ≤ T →
    |oscArea (p k) - Real.exp ((2*(1-lam/2+8*ψ-18*φ^2)-h)*((k:ℝ)*ε))*oscArea (p 0)| ≤ η := by
  let κ := 2*(1-lam/2+8*ψ-18*φ^2)-h
  let G := Real.exp (|κ| *T)
  have gpos : 0 < G := Real.exp_pos _
  have g1 : 1 ≤ G := Real.one_le_exp (mul_nonneg (abs_nonneg _) hT)
  obtain ⟨U,hU,seed⟩ := seed_F_bound M hM
  have up : 0 ≤ U := by linarith
  let Q := G*(U+1)+2
  have qp : 0 ≤ Q := by dsimp [Q]; positivity
  obtain ⟨K,hK,box⟩ := area_coercive 1 (by norm_num) Q qp
  obtain ⟨corr,law⟩ := localLaw lam h φ ψ
  obtain ⟨L,hL,law⟩ := law K hK
  have lp : 0 < L := by linarith
  let H := 1+L+T*L*G+G*L+L+U*G*|κ|
  have Hp : 0 < H := by dsimp [H]; positivity
  let ρ := min (1/L) (min (1/H) (η/H))
  have pos : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨ρ^2,sq_pos_of_pos pos,?_⟩
  intro ε E he hμ hE hEM p hx hu next
  let t := Real.sqrt ε
  have tp : 0 < t := Real.sqrt_pos.mpr he
  have t2 : t^2=ε := Real.sq_sqrt he.le
  have small : t ≤ ρ := Real.sqrt_le_iff.mpr ⟨pos.le,hμ⟩
  have tL := small.trans (min_le_left _ _)
  have tH1 := (le_div_iff₀ Hp).mp ((small.trans (min_le_right _ _)).trans (min_le_left _ _))
  have tHη := (le_div_iff₀ Hp).mp ((small.trans (min_le_right _ _)).trans (min_le_right _ _))
  have tL1 : t*L ≤ 1 := (le_div_iff₀ lp).mp tL
  have t1 : t ≤ 1 := by nlinarith only [tL1,mul_le_mul_of_nonneg_left hL tp.le]
  have elet : ε ≤ t := by rw [←t2]; nlinarith only [mul_le_mul_of_nonneg_left t1 tp.le]
  let F (i : ℕ) := oscArea (p i)
  let Z (i : ℕ) := F i+t*corr (p i)
  let time (i : ℕ) := (i:ℝ)*ε
  let g (i : ℕ) := Real.exp (κ*time i)
  let B (i : ℕ) := Real.exp (|κ| *time i)
  have dt (i : ℕ) : time (i+1) = time i+ε := by simp [time,add_mul]
  have dt2 (i : ℕ) : time (i+2) = time i+2*ε := by simp [time,add_mul]
  have tn (i : ℕ) : 0 ≤ time i := by dsimp [time]; positivity
  have gB (i : ℕ) : g i ≤ B i := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_abs_self _) (tn _))
  have Bcap (i : ℕ) (hi : time i ≤ T) : B i ≤ G :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
  have b1 (i : ℕ) : 1 ≤ B i := Real.one_le_exp (mul_nonneg (abs_nonneg _) (tn _))
  have fn (i : ℕ) : 0 < g i := Real.exp_pos _
  have l0 : Real.log (p 0).1 = -E := by rw [←Real.log_abs,hx,Real.log_exp]
  have f0 : |F 0| ≤ U := by simpa [F,oscArea,frame,phaseArea,l0,hu] using seed E hE hEM
  have uq : U ≤ Q := by
    dsimp [Q]; nlinarith only [mul_le_mul_of_nonneg_right g1 (show 0 ≤ U+1 by linarith)]
  have data (i : ℕ) (nz : (p i).1 ≠ 0) (hf : F i ≤ Q) := by
    obtain ⟨hl,hu'⟩ := box 1 (Real.log (p i).1) (p i).2 (by norm_num) (le_refl _) hf
    have hh := law t tp tL (p i) nz hl hu'
    have pairNext : p (i+2) = pair lam h (3*φ) (4*ψ) t (p i) := by
      change p ((i+1)+1) = _
      rw [next (i+1),next i]
      rfl
    dsimp only at hh
    rw [←next i,←pairNext] at hh
    exact hh
  have nz0 : (p 0).1 ≠ 0 := abs_pos.mp (hx ▸ Real.exp_pos _)
  have fq0 := (le_abs_self (F 0)).trans (f0.trans uq)
  have raw0 := data 0 nz0 fq0
  have zf (i : ℕ) (bound : |corr (p i)| ≤ L) : |Z i-F i| ≤ t*L := by
    simpa [Z,abs_mul,abs_of_pos tp] using mul_le_mul_of_nonneg_left bound tp.le
  have gap0 := zf 0 raw0.2.2.1
  have z0 : |Z 0| ≤ U+1 := by
    have v := abs_add_le (Z 0-F 0) (F 0)
    rw [sub_add_cancel] at v
    linarith
  let a := Real.exp (2*κ*ε)
  have ap : 0 ≤ a := (Real.exp_pos _).le
  have gn (i : ℕ) : g (i+2)=a*g i := by
    dsimp only [g,a]; rw [dt2,←Real.exp_add]; congr 1; ring
  have bn (i : ℕ) : a*B i ≤ B (i+2) := by
    dsimp only [a,B]; rw [←Real.exp_add,dt2]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self κ) he.le]
  have errcap (i : ℕ) (hi : time i ≤ T) : time i*L*t*B i ≤ T*L*t*G := by
    have lb := mul_le_mul hi (Bcap i hi) (Real.exp_pos _).le hT
    nlinarith only [mul_le_mul_of_nonneg_left lb (mul_nonneg lp.le tp.le)]
  have Tg : T*L*t*G ≤ 1 := by
    have hl : T*L*G ≤ H := by
      dsimp [H]; linarith [mul_nonneg gpos.le lp.le,mul_nonneg (mul_nonneg up gpos.le) (abs_nonneg κ)]
    nlinarith only [mul_le_mul_of_nonneg_left hl tp.le,tH1]
  have even (j : ℕ) (hi : time (2*j) ≤ T) :
      (p (2*j)).1 ≠ 0 ∧ F (2*j) ≤ Q ∧ |Z (2*j)-g (2*j)*Z 0| ≤ time (2*j)*L*t*B (2*j) := by
    induction j with
    | zero => simpa [g,time] using And.intro nz0 (And.intro fq0 (le_refl (0:ℝ)))
    | succ j ih =>
      rw [Nat.mul_succ] at hi ⊢
      let i := 2*j
      change time (i+2) ≤ T at hi
      have hi' : time i ≤ T := by rw [dt2] at hi; linarith
      obtain ⟨nz,hf,err⟩ := ih hi'
      obtain ⟨_,nz',_,cc,_,hh⟩ := data i nz hf
      change |Z (i+2)-Real.exp (2*κ*t^2)*Z i| ≤ L*t^3 at hh
      rw [t2] at hh
      change |Z (i+2)-a*Z i| ≤ L*t^3 at hh
      have ei : |Z (i+2)-g (i+2)*Z 0| ≤ time (i+2)*L*t*B (i+2) := by
        have tri := abs_add_le (Z (i+2)-a*Z i) (a*(Z i-g i*Z 0))
        rw [abs_mul,abs_of_nonneg ap] at tri
        rw [gn,show Z (i+2)-a*g i*Z 0=(Z (i+2)-a*Z i)+a*(Z i-g i*Z 0) by ring,dt2]
        have old := mul_le_mul_of_nonneg_left err ap
        have comp := mul_le_mul_of_nonneg_left (bn i) (show 0 ≤ time i*L*t from by have ht' := tn i; positivity)
        have rem := mul_le_mul_of_nonneg_left (b1 (i+2)) (show 0 ≤ L*t^3 by positivity)
        rw [←t2]
        nlinarith only [tri,hh,old,comp,rem,mul_nonneg (show 0 ≤ L*t^3 by positivity) (show 0 ≤ B (i+2) from (Real.exp_pos _).le)]
      have paid := (ei.trans (errcap _ hi)).trans Tg
      have near := (zf (i+2) cc).trans tL1
      have init := mul_le_mul ((gB (i+2)).trans (Bcap _ hi)) z0 (abs_nonneg _) gpos.le
      have init' := mul_le_mul_of_nonneg_left (le_abs_self (Z 0)) (fn (i+2)).le
      refine ⟨nz',?_,ei⟩
      change F (i+2) ≤ G*(U+1)+2
      linarith only [(abs_le.mp near).1,(abs_le.mp paid).2,init,init']
  have evenErr (j : ℕ) (hi : time (2*j) ≤ T) :
      |F (2*j)-g (2*j)*F 0| ≤ t*L+T*L*t*G+G*(t*L) := by
    let i := 2*j
    obtain ⟨nz,hf,err⟩ := even j hi
    have near := zf i (data i nz hf).2.2.1
    have ecap := err.trans (errcap i hi)
    have diff := abs_add_le (F i-Z i) ((Z i-g i*Z 0)+g i*(Z 0-F 0))
    have tri := abs_add_le (Z i-g i*Z 0) (g i*(Z 0-F 0))
    rw [abs_mul,abs_of_pos (fn i)] at tri
    rw [abs_sub_comm (Z i)] at near
    have init := mul_le_mul ((gB i).trans (Bcap i hi)) gap0 (abs_nonneg _) gpos.le
    change |F i-g i*F 0| ≤ _
    rw [show F i-g i*F 0 = F i-Z i+((Z i-g i*Z 0)+g i*(Z 0-F 0)) by ring]
    linarith only [diff,tri,near,ecap,init]
  intro k hk
  let j := k/2
  let i := 2*j
  have ik : i ≤ k := by dsimp [i,j]; omega
  have hi : time i ≤ T := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ik) he.le).trans hk
  have een := evenErr j hi
  change |F k-g k*F 0| ≤ η
  by_cases same : k=i
  · rw [same]
    apply le_trans een
    dsimp [H] at tHη
    nlinarith only [tHη,mul_nonneg tp.le lp.le,tp.le,
      mul_nonneg tp.le (mul_nonneg (mul_nonneg up gpos.le) (abs_nonneg κ))]
  · have odd : k=i+1 := by dsimp [i,j] at *; omega
    obtain ⟨nz,hf,_⟩ := even j hi
    obtain ⟨_,_,_,_,jump,_⟩ := data i nz hf
    change |F (i+1)-F i| ≤ L*t at jump
    have hbound (m : ℕ) (hm : time m ≤ T) : κ*time m ≤ |κ| *T :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (tn _)).trans
        (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
    have expLip := quartic_exp_lipschitz (hbound k hk) (hbound i hi)
    have diff : κ*time k - κ*time i = κ*ε := by rw [odd,dt]; ring
    rw [diff,abs_mul,abs_of_pos he] at expLip
    change |g k-g i| ≤ G*(|κ| *ε) at expLip
    have ev := mul_le_mul expLip f0 (abs_nonneg _) (by positivity)
    have ev' := mul_le_mul_of_nonneg_left elet (show 0 ≤ G*|κ| *U by positivity)
    have tri := abs_add_le (F k-F i) ((F i-g i*F 0)-(g k-g i)*F 0)
    have tri' := abs_sub (F i-g i*F 0) ((g k-g i)*F 0)
    rw [abs_mul] at tri'
    change |F k-g k*F 0| ≤ _
    rw [show F k-g k*F 0 = F k-F i+((F i-g i*F 0)-(g k-g i)*F 0) by ring]
    rw [←odd] at jump
    dsimp [H] at tHη
    nlinarith only [tri,tri',jump,een,ev,ev',tHη,tp.le]

/-- Conjugate the scaled recurrence back to the gradients of the polynomial loss. -/
theorem polynomial_from_local (law : LocalStatement) : PolynomialDriftStatement := by
  intro lam h φ ψ T M η hT hM hη
  obtain ⟨μ,hμ,estimate⟩ := propagate lam h φ ψ T M η hT hM hη law
  refine ⟨μ,hμ,?_⟩
  intro ε E x he he' hE hEM hx k hk
  let t := Real.sqrt ε
  have ht : 0 < t := Real.sqrt_pos.mpr he
  have ht2 : t^2=ε := Real.sq_sqrt he.le
  let o := orbit lam h φ ψ ε x
  let p (i : ℕ) : Phase := ((o i).1/t,(o i).2/t)
  have raw (i : ℕ) : (t*(p i).1,t*(p i).2) = o i := by
    apply Prod.ext <;> dsimp only [p] <;> field_simp
  have step (i : ℕ) : p (i+1)=scaled lam h (3*φ) (4*ψ) t (p i) := by
    have d := gd_scaled lam h φ ψ t (p i)
    rw [ht2,raw] at d
    change o (i+1) = _ at d
    dsimp only [p]
    rw [d]
    apply Prod.ext <;> dsimp only <;> field_simp <;> rfl
  have init : |(p 0).1|=Real.exp (-E) := by
    change |x/t| = _
    rw [abs_div,abs_of_pos ht,hx]
    change (t*Real.exp (-E))/t = _
    field_simp
  have meas (i : ℕ) : oscArea (p i)=measure ε (o i) := by
    change envF 1 (Real.log ((o i).1/t)) ((o i).2/t) =
      envF 1 (Real.log (|(o i).1|/t)) ((o i).2/t)
    rw [←Real.log_abs ((o i).1/t), abs_div,abs_of_pos ht]
  have h := estimate ε E he he' hE hEM p init (by simp [p,o,orbit]) step k hk
  rw [meas,meas] at h
  exact h

end EoS.R4.Action

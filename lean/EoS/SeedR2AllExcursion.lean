module

public import EoS.SeedR2AllExcursionStatement
public import EoS.ClassASeed

@[expose] public section
noncomputable section
namespace EoS.ClassA

/-- Until a fixed fraction of one natural-scale excursion time, even the
largest admissible seed stays strictly below the equilibrium variance. -/
theorem short_excursion (D : ℕ → Coeff) (T E ε x : ℝ) (z : ℕ → ℝ × ℝ)
    (z0 : z 0 = (x,0)) (next : ∀ i, z (i+1) = step (D i) ε (z i))
    (ht : 0 < T) (hE : 0 ≤ E) (hE' : E ≤ 1) (he : 0 < ε)
    (hx : |x| = Real.sqrt ε * Real.exp (-E))
    (hs : ε*budget T (1+2*E) ≤ 1/65536) (hview : Real.sqrt (ε*(1+E)) ≤ T) :
    ∃ k : ℕ, (k:ℝ)*ε ≤ T ∧ Real.sqrt (ε*(1+E))/1024 ≤ (z k).2 := by
  let R := Real.sqrt (ε*(1+E))
  let δ := Real.sqrt ε
  have rp : 0<R := Real.sqrt_pos.2 (by positivity)
  have dp : 0<δ := Real.sqrt_pos.2 he
  have rs : R^2=ε*(1+E) := Real.sq_sqrt (by positivity)
  have ds : δ^2=ε := Real.sq_sqrt he.le
  have db : δ ≤ R := by nlinarith [mul_nonneg he.le hE]
  have budget1 : 1 ≤ budget T (1+2*E) := by
    have ep : 1 ≤ Real.exp (512*(3*T+4)) := Real.one_le_exp (by linarith)
    dsimp [budget]
    nlinarith only [mul_le_mul_of_nonneg_left ep (show 0≤8*(16+3*(1+2*E)) by linarith),hE]
  have es : ε ≤ 1/65536 := by linarith only [mul_le_mul_of_nonneg_left budget1 he.le,hs]
  have grid : 256*ε ≤ δ := by
    apply le_of_sq_le_sq _ dp.le
    nlinarith only [ds,mul_nonneg he.le (show 0 ≤ 1/65536-ε by linarith)]
  have dsml : δ ≤ 1/2 := by nlinarith only [ds,es,dp]
  let K := ⌈R/(128*ε)⌉₊
  have denp : 0 < 128*ε := by positivity
  have klo : R ≤ (K:ℝ)*(128*ε) := (div_le_iff₀ denp).mp (Nat.le_ceil _)
  have khi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (a := R/(128*ε)) (by positivity)) denp
  rw [add_mul,div_mul_cancel₀ _ denp.ne'] at khi
  have time (i : ℕ) (hi : i ≤ K) : (i:ℝ)*ε ≤ R/64 := by
    have lt : (K:ℝ)*ε ≤ R/64 := by dsimp [K]; nlinarith only [khi,grid,db,he]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) he.le).trans lt
  have gain (i : ℕ) (hi : i ≤ K) : 4*(i:ℝ)*R ≤ 1/8 := by
    have p := mul_le_mul_of_nonneg_right (time i hi) rp.le
    apply (mul_le_mul_iff_left₀ he).mp
    nlinarith only [p,rs,mul_le_mul_of_nonneg_left hE' he.le]
  have expcap (w : ℝ) (hw : w ≤ 1/8) : Real.exp w ≤ 8/7 := by
    have e := Real.add_one_le_exp (-w)
    have ep := Real.exp_pos w
    have m := mul_le_mul_of_nonneg_right e ep.le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at m
    nlinarith only [m,mul_le_mul_of_nonneg_right hw ep.le]
  have env (i : ℕ) (hi : i ≤ K) :
      (i:ℝ)*ε/4 ≤ (z i).2 ∧ (z i).2 ≤ (i:ℝ)*ε ∧
      |(z i).1| ≤ δ*Real.exp (4*(i:ℝ)*R-E) := by
    induction i with
    | zero => simpa [z0,δ] using hx.le
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      obtain ⟨yl,yu,xu⟩ := ih hi'
      have cap := expcap (4*(i:ℝ)*R-E) (by linarith [gain i hi'])
      have xb : |(z i).1| ≤ δ*(8/7) := xu.trans (mul_le_mul_of_nonneg_left cap dp.le)
      have xsm : |(z i).1| ≤ 1 := by linarith
      have xsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr xb
      rw [sq_abs] at xsq
      have x2 : (z i).1^2 ≤ 3*ε/2 := by nlinarith only [xsq,ds,he]
      have yr : |(z i).2| ≤ R/64 :=
        abs_le.mpr ⟨by linarith [show 0≤(i:ℝ)*ε/4 by positivity],yu.trans (time i hi')⟩
      have axb : |(D i).a*(z i).1| ≤ δ*(8/7) := by
        rw [abs_mul]
        exact (mul_le_mul (D i).cubic xb (abs_nonneg _) (by norm_num)).trans (by ring_nf; rfl)
      have quart : |(z i).1^2*(4*(D i).psi (z i).1 + (z i).1*deriv (D i).psi (z i).1)| ≤ 3*ε/2 := by
        rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
        have q := mul_le_mul_of_nonneg_left ((D i).remainder _ xsm) (sq_nonneg (z i).1)
        simpa only [mul_one] using q.trans (by simpa only [mul_one] using x2)
      let n := (D i).a*(z i).1
      let g := (z i).1^2*(4*(D i).psi (z i).1 + (z i).1*deriv (D i).psi (z i).1)
      have fac : |-(1+((z i).2+n+g))| ≤ Real.exp (4*R) := by
        rw [abs_neg]
        have h1 := abs_add_le (1:ℝ) ((z i).2+n+g)
        rw [abs_one] at h1
        change |n| ≤ _ at axb
        change |g| ≤ _ at quart
        linarith only [h1,abs_add_le ((z i).2+n) g,abs_add_le (z i).2 n,yr,axb,quart,
          grid,db,rp,Real.add_one_le_exp (4*R)]
      have roll := (next i).trans (step_eq (D i) ε (z i).1 (z i).2)
      rw [roll]; dsimp only [Prod.fst,Prod.snd]; push_cast
      refine ⟨by linarith, by linarith [sq_nonneg (z i).1], ?_⟩
      rw [abs_mul]
      calc
        _ ≤ Real.exp (4*R)*(δ*Real.exp (4*(i:ℝ)*R-E)) := mul_le_mul fac xu (abs_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [mul_left_comm,←Real.exp_add]; congr 2; ring
  refine ⟨K,(time K le_rfl).trans (by change R ≤ T at hview; linarith),?_⟩
  have low := (env K le_rfl).1
  change R/1024 ≤ (z K).2
  linarith

theorem all_seed_excursion : AllSeedExcursionStatement := by
  intro D T E ε x ht hE he hx hs hv
  obtain ⟨nz,_,initial⟩ := seed_data he hE hx
  have upper := (boundary_tracking D T (1+2*E) ε x 0 ht.le (by linarith) he nz initial hs).1
  refine ⟨fun k hk => (upper k hk).2.2,?_⟩
  by_cases h : 1 ≤ E
  · obtain ⟨k,hk,exc⟩ := (seed_excursion D T E ε x ht h he hx hs hv).2
    exact ⟨k,hk,by linarith [Real.sqrt_nonneg (ε*(1+E))]⟩
  · exact short_excursion (fun _ => D) T E ε x (orbit D ε x 0) rfl (fun _ => rfl)
      ht hE (le_of_not_ge h) he hx hs hv

theorem natural_seed_witness : ∃ ε x : ℝ, 0<ε ∧ |x|=Real.sqrt ε*Real.exp (-0) ∧
    ε*budget 1 (1+2*0) ≤ 1/65536 ∧ Real.sqrt (ε*(1+0)) ≤ 1 ∧
    ∃ k : ℕ, (k:ℝ)*ε ≤ 1 ∧ Real.sqrt ε/1024 ≤ (orbit exampleCoeff ε x 0 k).2 := by
  let B := budget 1 (1+2*0)
  have bp : 0 < B := by dsimp [B,budget]; positivity
  let ε := 1/(65536*(1+B))
  have ep : 0 < ε := by dsimp [ε]; positivity
  have eq : ε*(1+B)=1/65536 := by dsimp [ε]; field_simp
  have hs : ε*B ≤ 1/65536 := by linarith only [eq,ep]
  have view : Real.sqrt (ε*(1+0)) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,
    by nlinarith only [eq,mul_nonneg ep.le bp.le]⟩
  have hx : |Real.sqrt ε|=Real.sqrt ε*Real.exp (-0) := by simp
  obtain ⟨k,hk,hy⟩ := (all_seed_excursion exampleCoeff 1 0 ε (Real.sqrt ε)
    (by norm_num) le_rfl ep hx hs view).2
  exact ⟨ε,_,ep,hx,hs,view,k,hk,by simpa using hy⟩

example : type_of% all_seed_excursion = AllSeedExcursionStatement := rfl
#print axioms all_seed_excursion
#print axioms natural_seed_witness
end EoS.ClassA

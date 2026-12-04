module

public import EoS.R4ExitCrossingStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Exit

private abbrev V (ε : ℝ) (i : ℕ) := en ε (q ε i) (y ε i)
private abbrev W (ε : ℝ) (i : ℕ) := virial ε (q ε i) (y ε i)

private theorem compare {ε : ℝ} (he : 0<ε) (i : ℕ) (tube : |y ε i|≤1/4) :
    0≤V ε i ∧ V ε i / 2 ≤ W ε i ∧ W ε i ≤ 2*V ε i := by
  obtain ⟨hl,hu⟩ := abs_le.mp tube
  have p := (pot_bounds he (qpos he i)).1
  have m := (sq_nonneg _).trans (normal_bounds tube).1
  dsimp only [V,W,en,virial]
  constructor
  · linarith only [p,m]
  constructor
  · nlinarith only [mul_nonneg p (show 0≤1/2+y ε i/1024 by linarith),m]
  · nlinarith only [mul_nonneg p (show 0≤1-y ε i/1024 by linarith),m]

private theorem energy_step {ε : ℝ} (he : 0<ε) (i : ℕ)
    (hy : |y ε i|≤1/4) (hY : |y ε (i+1)|≤1/4) : V ε i ≤ V ε (i+1) := by
  let u := y ε i
  let v := y ε (i+1)
  have f : (1+2*u)*(1+(-(q ε i-2*ε)))=1+2*v := by
    dsimp [u,v]; rw [(update ε i).2]; ring
  have a : 0<1+2*u := by dsimp [u]; linarith [(abs_le.mp hy).1]
  have b : 0<1+2*v := by dsimp [v]; linarith [(abs_le.mp hY).1]
  have h := (log_update he (qpos he i) hy hY (update ε i).1 (update ε i).2).2
  have g₁ := (gap_bounds (show 0<1+(u+u^2) by linarith only [Confinement.multiplier_pos u])).1
  have g₂ := (gap_bounds (pos_of_mul_pos_right (f ▸ b) a.le)).1
  change V ε (i+1)-V ε i = q ε i*(u+u^2)^2+4*ε*gap (u+u^2)+(v-u)^2+gap (-(q ε i-2*ε))/2 at h
  have nn : 0≤q ε i*(u+u^2)^2+4*ε*gap (u+u^2)+(v-u)^2+gap (-(q ε i-2*ε))/2 := by positivity [qpos he i]
  linarith only [h,nn]

private theorem virial_growth {ε : ℝ} (he : 0<ε) (tiny : ε≤1/4) {i j : ℕ} (ij : i≤j)
    (tube : ∀ l≤j, |y ε l|≤1/4) :
    W ε i*Real.exp (((j:ℝ)-(i:ℝ))*ε/65536)≤W ε j := by
  have logb := (gap_bounds (show 0<1+ε/32768 by positivity)).2
  have ex : Real.exp (ε/65536) ≤ 1+ε/32768 := by
    apply (Real.le_log_iff_exp_le (by positivity)).mp
    by_contra! h
    have v := mul_lt_mul_of_pos_right h (show 0<1+ε/32768 by positivity)
    unfold gap at logb
    nlinarith only [v,logb,mul_nonneg he.le (show 0≤1-ε by linarith)]
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j ij ih =>
    have prev := tube j (by omega)
    have mul := (tube_step he (qpos he j) prev (tube _ le_rfl) (update ε j).1 (update ε j).2).2
    have hj := ih (fun l hl => tube l (by omega))
    have c := compare he j prev
    have w0 : 0≤W ε j := by linarith only [c.1,c.2.1]
    have m := mul_le_mul hj ex (Real.exp_pos _).le w0
    rw [mul_assoc,←Real.exp_add] at m
    apply le_trans _ (m.trans mul)
    rw [Nat.cast_succ]; apply le_of_eq; congr 2; ring

private theorem overshoot {ε R A : ℝ} (he : 0<ε) (eR : ε≤R) (rBound : R≤1/10000)
    (i : ℕ) (lo : V ε i < A) (aR : A≤R) (hy : |y ε i|≤1/4) (hY : |y ε (i+1)|≤1/4) :
    V ε (i+1) ≤ 3*A/2+ε/2 := by
  have h := (tube_step he (qpos he i) hy hY (update ε i).1 (update ε i).2).1
  have hn := (sq_nonneg _).trans (normal_bounds hy).1
  have qp := (pot_bounds he (qpos he i)).2.2
  have v0 := (compare he i hy).1
  have qu : q ε i+ε≤11*R := by dsimp [V,en] at lo; linarith only [hn,qp,lo,aR,eR]
  have sm : 1+256*(q ε i+ε)≤3/2 := by linarith
  have b := mul_le_mul_of_nonneg_left sm (add_nonneg v0 he.le)
  linarith only [h,b,lo]

theorem band_endpoints : BandEndpoints := by
  classical
  intro N R hN hR hRu
  have Np : 0<N := by linarith
  let A := 65536*|Real.log (2*N/seed)|+1
  have ap : 0<A := by dsimp [A]; positivity
  refine ⟨A,min (R/N) (1/8192),ap,lt_min (div_pos hR Np) (by norm_num),?_⟩
  intro ε he he' n hk
  have tiny : ε≤1/4 := by linarith only [he'.trans (min_le_right _ _)]
  have NR := (le_div_iff₀ Np).mp (he'.trans (min_le_left _ _))
  have eR : ε≤R := by nlinarith only [NR,mul_nonneg he.le (sub_nonneg.mpr hN)]
  have tube (l : ℕ) (hl : l≤n) : |y ε l|≤1/4 := hk.2 l (by omega)
  have last := before_exit he n (tube n le_rfl) hk.1
  have rlast : R≤V ε n := by linarith only [last,hRu,he'.trans (min_le_right _ _)]
  have existsR : ∃ l : ℕ, R≤V ε l := ⟨n,rlast⟩
  let j := Nat.find existsR
  have hj : R≤V ε j := Nat.find_spec existsR
  have jn : j≤n := Nat.find_min' existsR rlast
  have lowj {l : ℕ} (hl : l<j) : V ε l<R := lt_of_not_ge (Nat.find_min existsR hl)
  have nR : N*ε≤R := by linarith only [NR]
  have existsN : ∃ l : ℕ, N*ε≤V ε l := ⟨j,nR.trans hj⟩
  let i := Nat.find existsN
  have hi : N*ε≤V ε i := Nat.find_spec existsN
  have ij : i≤j := Nat.find_min' existsN (nR.trans hj)
  have lowi {l : ℕ} (hl : l < i) : V ε l<N*ε := lt_of_not_ge (Nat.find_min existsN hl)
  have se : seed≤1 := by
    have lg := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    dsimp [seed]; linarith
  have initV : V ε 0≤ε := by
    rw [V,(init he).1]
    simpa using mul_le_mul_of_nonneg_left se he.le
  have hI : V ε i≤(2*N+1)*ε := by
    cases ei : i with
    | zero => nlinarith only [initV,mul_nonneg Np.le he.le]
    | succ l =>
      have s := overshoot he eR hRu l (lowi (l:=l) (by omega)) nR
          (tube _ (by omega)) (tube _ (by omega))
      nlinarith only [s,mul_nonneg Np.le he.le,he]
  have hJ : V ε j≤2*R := by
    cases ej : j with
    | zero => linarith only [initV,eR,hR]
    | succ l =>
      have s := overshoot he eR hRu l (lowj (l:=l) (by omega)) le_rfl
        (tube _ (by omega)) (tube _ (by omega))
      linarith only [s,eR]
  have tI : (i:ℝ)*ε≤A := by
    cases ei : i with
    | zero => simpa using ap.le
    | succ l =>
      have pre := lowi (l:=l) (by omega)
      have vi := virial_growth he tiny (i:=0) (j:=l) (by omega) (fun u hu => tube _ (by omega))
      change virial ε (q ε 0) (y ε 0)*_≤_ at vi
      rw [(init he).2] at vi
      have up := (compare he l (tube _ (by omega))).2.2
      have ex : Real.exp ((l:ℝ)*ε/65536)≤2*N/seed := by
        apply (le_div_iff₀ seed_pos).mpr
        apply (mul_le_mul_iff_right₀ he).mp
        simp only [Nat.cast_zero,sub_zero] at vi
        linarith only [vi,up,pre]
      have lg := (Real.le_log_iff_exp_le (show 0<2*N/seed by positivity [seed_pos])).mpr ex
      dsimp [A]; rw [Nat.cast_succ]
      linarith only [lg,le_abs_self (Real.log (2*N/seed)),tiny]
  have tJ : ((n:ℝ)-(j:ℝ))*ε≤65536*Real.log ((100/R)*(1+(n:ℝ)*ε)) := by
    have vi := virial_growth he tiny jn tube
    have up := cap he tiny n tube
    have start := (compare he j (tube _ jn)).2.1
    have m := mul_le_mul_of_nonneg_right (show R/2≤W ε j by linarith only [hj,start]) (Real.exp_pos (((n:ℝ)-(j:ℝ))*ε/65536)).le
    have ex : Real.exp (((n:ℝ)-(j:ℝ))*ε/65536)≤(100/R)*(1+(n:ℝ)*ε) := by
      apply (mul_le_mul_iff_right₀ hR).mp
      field_simp [hR.ne']
      linarith only [m,vi,up]
    have lg := (Real.le_log_iff_exp_le (show 0<(100/R)*(1+(n:ℝ)*ε) by positivity)).mpr ex
    linarith only [lg]
  refine ⟨i,j,ij,jn,tI,tJ,hi,hI,hj,hJ,?_⟩
  intro l il lj
  have grow : V ε i≤V ε l := by
    induction l,il using Nat.le_induction with
    | base => exact le_rfl
    | succ l il ih => exact (ih (by omega)).trans (energy_step he l (tube _ (by omega)) (tube _ (by omega)))
  exact ⟨hi.trans grow,lowj lj,tube _ (by omega),tube _ (by omega)⟩

#print axioms band_endpoints
end EoS.R4.Exit

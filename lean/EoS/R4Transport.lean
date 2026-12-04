module

public import EoS.R4RateStatement

@[expose] public section
noncomputable section
namespace EoS.R4
open Set

private theorem next_error {P Q W V b c : Plane} {s h L : ℝ} (hs : 0 ≤ s)
    (hp : ‖Q-P-s • b‖ ≤ h) (hw : ‖V-W-s • c‖ ≤ h)
    (hf : ‖b-c‖ ≤ L*‖P-W‖) :
    ‖Q-V‖ ≤ (1+s*L)*‖P-W‖+2*h := by
  have eqn : Q-V = (Q-P-s • b) - (V-W-s • c) + ((P-W)+s • (b-c)) := by
    rw [smul_sub]; abel
  rw [eqn]
  calc
    _ ≤ (‖Q-P-s • b‖+‖V-W-s • c‖)+(‖P-W‖+‖s • (b-c)‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_add_le _ _))
    _ ≤ _ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
      linarith only [hp, hw, mul_le_mul_of_nonneg_left hf hs]

private def envelope (L δ t : ℝ) := L*δ*(1+2*t)*Real.exp (L*t)

private theorem next_envelope {L δ t : ℝ} (hL : 0 < L) (hd : 0 < δ) (ht : 0 ≤ t) :
    (1+δ^2*L)*envelope L δ t+2*(L*δ^3) ≤ envelope L δ (t+δ^2) := by
  have h := Real.add_one_le_exp (L*δ^2)
  have he := Real.one_le_exp (show 0 ≤ L*t by positivity)
  have he' := Real.one_le_exp (show 0 ≤ L*δ^2 by positivity)
  have he2 := one_le_mul_of_one_le_of_one_le he he'
  have cmp := mul_le_mul_of_nonneg_left h (show 0 ≤ envelope L δ t by unfold envelope; positivity)
  have add := mul_le_mul_of_nonneg_left he2 (show 0 ≤ 2*(L*δ^3) by positivity)
  unfold envelope at *
  rw [mul_add L t,Real.exp_add]
  linarith only [cmp,add]

private theorem envelope_mono {L δ t T : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ δ) (ht : 0 ≤ t)
    (htT : t ≤ T) : envelope L δ t ≤ envelope L δ T := by
  have hT := ht.trans htT
  unfold envelope; gcongr

theorem initial_area {D : Data} {x E ε z : ℝ} (he : 0<ε)
    (hx : |x|=Real.sqrt ε*Real.exp (-E)) :
    physical D ε ⟨x,0,z⟩=physical D 1 ⟨Real.exp (-E),0,z⟩ := by
  simp [physical,D.sheet,hx,(Real.sqrt_pos.mpr he).ne',abs_of_pos (Real.exp_pos _)]

theorem nonzero_rate_of_compactJet (jet : CompactJet) : ∀ (D : Data) T Y, 0 ≤ T → Flow D T Y →
  ∀ M : ℝ, 0 ≤ M → ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E x : ℝ,
  0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M → |x|=Real.sqrt ε*Real.exp (-E) →
  ∀ k : ℕ, (k:ℝ)*ε ≤ T →
    let p := orbit D ε x (Y 0) k
    p.x≠0 ∧ |p.r|+max |p.z-Y ((k:ℝ)*ε)|
      |physical D ε p-physical D ε ⟨x,0,Y 0⟩*factor D Y ((k:ℝ)*ε)| ≤ C*Real.sqrt ε := by
  intro D T Y hT sol M hM
  obtain ⟨L,ρ,hL,hρ,J,localEst⟩ := jet D T Y hT sol M hM
  have hLp : 0 < L := by linarith
  let B := L+L*(1+2*T)*Real.exp (L*T)
  have hB : 0 < B := by dsimp [B]; positivity
  let d := min (1/L) (ρ / B)
  have hd : 0 < d := lt_min (by positivity) (div_pos hρ hB)
  refine ⟨B,d^2,hB,sq_pos_of_pos hd,?_⟩
  intro ε E x he hem hE hEM hx k hk
  let δ := Real.sqrt ε
  have hδ : 0 < δ := Real.sqrt_pos.mpr he
  have sq : δ^2=ε := Real.sq_sqrt he.le
  have cap : δ ≤ d := Real.sqrt_le_iff.mpr ⟨hd.le,hem⟩
  have lim := (le_div_iff₀ hB).mp (cap.trans (min_le_right _ _))
  have small : L*δ+envelope L δ T ≤ ρ := by
    dsimp [B] at lim; unfold envelope; linarith only [lim]
  let o := orbit D ε x (Y 0)
  let time (i : ℕ) := (i:ℝ)*ε
  let ref (i : ℕ) := refPath D Y E (time i)
  let obs' (i : ℕ) := obs D ε (o i)
  let corr (i : ℕ) : Plane := ((o i).z,J δ (o i))
  have t0 : time 0=0 := by simp [time]
  have tn (i : ℕ) : time (i+1)=time i+ε := by simp [time,add_mul]
  have tp (i : ℕ) : 0 ≤ time i := by dsimp [time]; positivity
  have start : obs' 0 = ref 0 := by
    simp [ref,t0,refPath,obs',o,orbit,obs, factor,initial_area he hx]
  have nz : (o 0).x ≠ 0 := abs_pos.mp (hx ▸ mul_pos hδ (Real.exp_pos _))
  have step (i : ℕ) (hi : time (i+1) ≤ T) (hn : (o i).x ≠ 0)
      (hg : |(o i).r|+‖obs' i-ref i‖ ≤ ρ) :
      (o (i+1)).x ≠ 0 ∧
      ‖obs' i-corr i‖+|(o i).r| ≤ L*δ ∧
      ‖obs' (i+1)-corr (i+1)‖+|(o (i+1)).r| ≤ L*δ ∧
      ‖corr (i+1)-ref (i+1)‖ ≤ (1+δ^2*L)*‖corr i-ref i‖+2*(L*δ^3) := by
    have H := localEst δ E (time i) hδ (cap.trans (min_le_left _ _)) hE hEM (tp i)
      (by rwa [sq,← tn]) (o i) hn (by simpa only [sq] using hg)
    dsimp only at H
    rw [sq,←tn] at H
    obtain ⟨nz',a,b,c,e,f⟩ := H
    refine ⟨nz',a,b,?_⟩
    rw [sq]; exact next_error he.le c e f
  have raw0 : |(o 0).r|+‖obs' 0-ref 0‖ ≤ ρ := by
    rw [start,sub_self,norm_zero]; simpa [o,orbit] using hρ.le
  have result (hk1 : 0 < k) : (o k).x ≠ 0 ∧ |(o k).r|+‖obs' k-ref k‖ ≤ L*δ+envelope L δ T := by
    have first : time (0+1) ≤ T := by
      apply le_trans _ hk
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk1) he.le
    have init := (step 0 first nz raw0).2.1
    have IH (i : ℕ) (hi : time i ≤ T) :
        (o i).x ≠ 0 ∧ |(o i).r|+‖obs' i-ref i‖ ≤ L*δ+envelope L δ T ∧
        ‖corr i-ref i‖ ≤ envelope L δ (time i) := by
      induction i with
      | zero =>
        refine ⟨nz,?_,?_⟩
        · rw [start,sub_self,norm_zero]
          simp only [o,orbit,abs_zero,add_zero]
          unfold envelope; positivity
        · rw [←start,norm_sub_rev,t0]
          simpa [envelope,o,orbit] using init
      | succ i ih =>
        have prev : time i ≤ T := by rw [tn] at hi; linarith
        obtain ⟨nzi,rawi,ci⟩ := ih prev
        obtain ⟨nzn,_,gap,prop⟩ := step i hi nzi (rawi.trans small)
        have bound : ‖corr (i+1)-ref (i+1)‖ ≤ envelope L δ (time (i+1)) := by
          rw [tn,←sq]
          apply prop.trans
          apply le_trans _ (next_envelope hLp hδ (tp i))
          gcongr
        have tri := norm_sub_le_norm_sub_add_norm_sub (obs' (i+1)) (corr (i+1)) (ref (i+1))
        have mono := envelope_mono hLp.le hδ.le (tp (i+1)) hi
        exact ⟨nzn,by linarith only [tri,gap,bound,mono],bound⟩
    exact ⟨(IH k hk).1,(IH k hk).2.1⟩
  have finish : |(o k).r|+‖obs' k-ref k‖ ≤ B*δ := by
    by_cases h : k=0
    · subst k; rw [start,sub_self,norm_zero]; simp [o,orbit]; positivity
    · have R := (result (Nat.pos_of_ne_zero h)).2
      unfold envelope at R
      dsimp [B]; linarith only [R]
  refine ⟨?_,?_⟩
  · by_cases h : k=0
    · simpa [h] using nz
    · exact (result (Nat.pos_of_ne_zero h)).1
  change |(o k).r|+max _ _ ≤ B*δ
  rw [initial_area he hx]; exact finish

theorem joint_rate_of_compactJet (jet : CompactJet) : BoundedRateStatement := by
  intro D T Y ht flow M hm
  obtain ⟨C,μ,c,m,H⟩ := nonzero_rate_of_compactJet jet D T Y ht flow M hm
  exact ⟨C,μ,c,m,fun ε E x he he' hE hem hx k hk => (H ε E x he he' hE hem hx k hk).2⟩

theorem drift_of_compactJet : ConditionalDriftStatement := by
  intro jet D T Y ht flow M η hm hη
  obtain ⟨C,μ,hc,hμ,law⟩ := joint_rate_of_compactJet jet D T Y ht flow M hm
  refine ⟨min μ ((η/C)^2),lt_min hμ (sq_pos_of_pos (div_pos hη hc)),?_⟩
  intro ε E x he he' hE hem hx k hk
  have H := law ε E x he (he'.trans (min_le_left _ _)) hE hem hx k hk
  dsimp only at H
  have temp := Real.sqrt_le_iff.mpr ⟨(div_pos hη hc).le,he'.trans (min_le_right _ _)⟩
  have sm := (le_div_iff₀ hc).mp temp
  linarith only [H, le_max_right |(orbit D ε x (Y 0) k).z-Y (↑k*ε)|
    |physical D ε (orbit D ε x (Y 0) k)-physical D ε ⟨x,0,Y 0⟩*factor D Y (↑k*ε)|,
    abs_nonneg (orbit D ε x (Y 0) k).r,sm]

end EoS.R4

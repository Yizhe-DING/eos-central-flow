module

public import EoS.R3AverageAlgebra
public import EoS.R3PhaseStep
public import EoS.R3CompactPhase

@[expose] public section
noncomputable section
namespace EoS.R3.Action

/-- Telescoping the corrected area uses only local energy transport, a compact
    phase estimate, and the second-order expansion of the map. -/
theorem adiabatic_map (Uwell : UniversalCorrector)
    (stepMap : (ℝ → ℝ) → ℝ → Sliding.Point → Sliding.Point)
    (loc : LocalFor stepMap) (trans : TransportFor stepMap) (A : ℝ → ℝ)
    (hA : Good A) (phaseStep : PhaseStepFor stepMap A)
    (T M η : ℝ) (hT : 0 ≤ T) (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x₀ : ℝ, 0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M →
    |x₀| = Real.sqrt ε * Real.exp (-E) → ∀ k : ℕ, (k:ℝ)*ε ≤ T →
    |stateArea A ε (mapOrbit stepMap A ε x₀ k) -
      stateArea A ε (mapOrbit stepMap A ε x₀ 0) * A ((k:ℝ)*ε)/A 0| ≤ η := by
  obtain ⟨h,P,C,law⟩ := Uwell
  obtain ⟨K₀,hK,μ,hμ,compact⟩ := compact_map_phase stepMap loc trans A hA T hT M hM
  let cap := K₀+1
  obtain ⟨B,hB2,hBK,step⟩ := phaseStep cap (by dsimp [cap]; linarith)
  have hB : 0 < B := by linarith
  obtain ⟨L,hL1,test⟩ := law B (by linarith)
  have hL : 0 < L := by linarith
  obtain ⟨U,hU1,hU⟩ := seed_F_bound M hM
  let Q := B+Real.exp (2*B)
  let N := L*(5+6*B+B*Q)
  let budget := 2*(T*N+8*L)+U*T*B
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hbudget : 0 < budget+1 := by dsimp [budget]; positivity
  let ρ := min (1/B) (min (1/L) (η/(budget+1)))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨min μ (ρ^2),lt_min hμ (sq_pos_of_pos hρ),?_⟩
  intro ε E x he he' hE hEM hx k hk
  let t := Real.sqrt ε
  have ht : 0 < t := Real.sqrt_pos.mpr he
  have tsq : t^2 = ε := Real.sq_sqrt he.le
  have htρ : t ≤ ρ := Real.sqrt_le_iff.mpr ⟨hρ.le,he'.trans (min_le_right _ _)⟩
  have htB := htρ.trans (min_le_left _ _)
  have htL := htρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htη := htρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  let o := mapOrbit stepMap A ε x
  let b (i : ℕ) := phaseB (o i)
  let l (i : ℕ) := phaseL t (o i)
  let u (i : ℕ) := phaseU t (o i)
  let a (i : ℕ) := A (o i).z
  let F (i : ℕ) := envF (b i) (l i) (u i)
  let χ (i : ℕ) := C (b i) (l i) (u i)
  let D (i : ℕ) := h (b i) (l i) (u i)*K (b i) (l i) (u i)
  let Z (i : ℕ) := F i+t*(a i*D i+χ i/a i)
  have ha (i : ℕ) : 1/2 ≤ a i ∧ a i ≤ 2 := ⟨(hA.2 _).1,(hA.2 _).2.1⟩
  have haabs (i : ℕ) : |a i| ≤ 2 := by rw [abs_of_nonneg (by linarith [(ha i).1] : 0 ≤ a i)]; exact (ha i).2
  have compact' (i : ℕ) (hi : (i:ℝ)*ε ≤ T) :
      (o i).x ≠ 0 ∧ |l i| ≤ cap ∧ |u i| ≤ cap ∧ |b i| ≤ cap ∧ 1/2 ≤ b i := by
    obtain ⟨hn,hl,hu,hb,hb'⟩ := compact ε E x he (he'.trans (min_le_left _ _)) hE hEM hx i hi
    have lecap : K₀ ≤ cap := by dsimp [cap]; linarith
    exact ⟨hn,hl.trans lecap,hu.trans lecap,hb.trans lecap,hb'⟩
  have coeff (i : ℕ) (hi : (i:ℝ)*ε ≤ T) :
      |χ i| ≤ L ∧ |D i| ≤ L := by
    obtain ⟨_,hl,hu,hb,hb'⟩ := compact' i hi
    have zB : |(0:ℝ)| ≤ B := by simpa using hB.le
    have v := test (b i) (l i) (u i) 0 0 0 0 t hb' (hb.trans hBK) (hl.trans hBK)
      (hu.trans hBK) zB zB zB zB ht htL
    exact ⟨v.2.2.1,v.2.2.2.1⟩
  have corr (i : ℕ) (hi : (i:ℝ)*ε ≤ T) : |Z i-F i| ≤ 4*L*t := by
    obtain ⟨hχ,hD⟩ := coeff i hi
    have div : |χ i/a i| ≤ 2*L := by
      rw [abs_div,abs_of_pos (by linarith [(ha i).1] : 0 < a i),div_le_iff₀ (by linarith [(ha i).1] : 0 < a i)]
      nlinarith only [hχ,mul_le_mul_of_nonneg_right (ha i).1 hL.le]
    simp only [Z,add_sub_cancel_left,abs_mul,abs_of_pos ht]
    have bound := abs_add_le (a i*D i) (χ i/a i)
    rw [abs_mul] at bound
    have prod := mul_le_mul (haabs i) hD (abs_nonneg _) (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left (show |a i*D i+χ i/a i| ≤ 4*L by linarith) ht.le]
  have local_step (i : ℕ) (hi : ((i+1:ℕ):ℝ)*ε ≤ T) :
      |Z (i+1)-Z i| ≤ N*t^3 ∧ |(o (i+1)).z-(o i).z-ε| ≤ B*t^3 := by
    have hi0 : (i:ℝ)*ε ≤ T := by rw [Nat.cast_succ,add_mul] at hi; linarith
    obtain ⟨hn,hl,hu,hb,hb'⟩ := compact' i hi0
    obtain ⟨w,j,bs,ls,us,wB,jB,vB,hw,hj,hda⟩ := step t (o i) ht htB hn hb hl hu
    have stepO : stepMap A (t^2) (o i) = o (i+1) := by rw [tsq]; rfl
    rw [stepO] at bs ls us hda
    change b (i+1) = b i+t^2*w at bs
    change l (i+1) = l i+t*a i*u i+t^2*j at ls
    change u (i+1) = u i+t*a i*drive (b i) (l i)+t^2*(-(a i)^2*u i*Real.exp (2*l i)) at us
    have law' := test (b i) (l i) (u i) (a i) w j (-(a i)^2*u i*Real.exp (2*l i)) t
      hb' (hb.trans hBK) (hl.trans hBK) (hu.trans hBK) ((haabs i).trans hB2) wB jB vB ht htL
    dsimp only at law'
    rw [← bs,← ls,← us] at law'
    obtain ⟨pB,hB',_,_,e1,e2,e3⟩ := law'
    obtain ⟨χB,DB⟩ := coeff (i+1) hi
    have expb : Real.exp (2*l i) ≤ Real.exp (2*B) :=
      Real.exp_le_exp.mpr (by linarith [(le_abs_self (l i)).trans (hl.trans hBK)])
    have fB : |drive (b i) (l i)| ≤ Q := by
      unfold drive
      have hh := abs_sub (b i) (Real.exp (2*l i)/2)
      rw [abs_of_pos (by positivity : 0 < Real.exp (2*l i)/2)] at hh
      dsimp [Q]; linarith [hb.trans hBK,Real.exp_pos (2*B)]
    have e3' : |D (i+1)-D i-t*a i*h (b i) (l i) (u i)*
        ((Real.exp (2*l i)+drive (b i) (l i))*(u i)^2-(drive (b i) (l i))^2)/2| ≤ L*t^2 := by
      dsimp [D]
      simpa only [flowK,mul_div_assoc] using e3
    refine ⟨corrected_step_bound ht (ha i).1 (ha i).2 (ha (i+1)).1 hB.le hL.le fB
      hda hw hj pB hB' χB DB e1 e2 e3',?_⟩
    change 1+(o (i+1)).z = (1+(o i).z)+t^2*w at bs
    have dzid : (o (i+1)).z-(o i).z-ε=t^2*(w-1) := by nlinarith only [bs,tsq]
    rw [dzid, abs_mul,abs_of_nonneg (sq_nonneg t)]
    nlinarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg t)]
  have sum (i : ℕ) (hi : (i:ℝ)*ε ≤ T) :
      |Z i-Z 0| ≤ (i:ℝ)*(N*t^3) ∧ |(o i).z-(i:ℝ)*ε| ≤ (i:ℝ)*(B*t^3) := by
    induction i with
    | zero => simp [o,mapOrbit]
    | succ i ih =>
      have hi0 : (i:ℝ)*ε ≤ T := by rw [Nat.cast_succ,add_mul] at hi; linarith
      obtain ⟨ds,dz⟩ := local_step i hi
      obtain ⟨prev,prevz⟩ := ih hi0
      rw [Nat.cast_succ]
      constructor
      · linarith only [abs_sub_le (Z (i+1)) (Z i) (Z 0), ds,prev]
      · have iden : (o (i+1)).z-((i:ℝ)+1)*ε =
            ((o (i+1)).z-(o i).z-ε)+((o i).z-(i:ℝ)*ε) := by ring
        rw [iden]; linarith only [abs_add_le ((o (i+1)).z-(o i).z-ε) ((o i).z-(i:ℝ)*ε),dz,prevz]
  obtain ⟨hz,hz'⟩ := sum k hk
  have kε : (k:ℝ)*t^2 ≤ T := tsq ▸ hk
  have per : |Z k-Z 0| ≤ T*N*t := by nlinarith only [hz,mul_le_mul_of_nonneg_right kε (mul_nonneg hN ht.le)]
  have znear : |(o k).z-(k:ℝ)*ε| ≤ T*B*t := by nlinarith only [hz',mul_le_mul_of_nonneg_right kε (mul_nonneg hB.le ht.le)]
  have zeroTime : ((0:ℕ):ℝ)*ε ≤ T := by simpa using hT
  have nearF : |F k-F 0| ≤ (T*N+8*L)*t := by
    have aa := abs_sub_le (F k) (Z k) (F 0)
    have bb := abs_sub_le (Z k) (Z 0) (F 0)
    rw [abs_sub_comm (F k) (Z k)] at aa
    nlinarith only [aa,bb,corr k hk,corr 0 zeroTime,per]
  have lzero : l 0 = -E := by
    change Real.log (|x|/Real.sqrt ε) = -E
    rw [hx,mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr he).ne',Real.log_exp]
  have Fzero : |F 0| ≤ U := by
    have b0 : b 0 = 1 := by simp [b,o,mapOrbit,phaseB]
    have u0 : u 0 = 0 := by simp [u,o,mapOrbit,phaseU]
    simpa only [F,b0,u0,lzero] using hU E hE hEM
  have az : |a k-A ((k:ℝ)*ε)| ≤ T*B*t := by
    obtain ⟨s,hs,eq⟩ := slope_secant hA ((k:ℝ)*ε) (o k).z
    change |A (o k).z-A ((k:ℝ)*ε)| ≤ _
    rw [eq,add_sub_cancel_left,abs_mul]
    exact (mul_le_mul hs znear (abs_nonneg _) (by norm_num)).trans (by simp)
  have hpos : 0 < A 0 := by linarith [(hA.2 0).1]
  rw [state_scale A hA ε (o k) (by linarith [(compact' k hk).2.2.2.2] : 0 < b k),
      state_scale A hA ε (o 0) (show 0 < 1+(o 0).z by change 0 < (1:ℝ)+0; norm_num)]
  change |a k * F k - (A 0 * F 0) * A ((k:ℝ)*ε)/A 0| ≤ η
  rw [show (A 0 * F 0) * A ((k:ℝ)*ε)/A 0 = A ((k:ℝ)*ε) * F 0 by field_simp,
    show a k*F k-A ((k:ℝ)*ε)*F 0 = a k*(F k-F 0)+(a k-A ((k:ℝ)*ε))*F 0 by ring]
  have err := abs_add_le (a k*(F k-F 0)) ((a k-A ((k:ℝ)*ε))*F 0)
  rw [abs_mul,abs_mul] at err
  have h₁ := mul_le_mul (haabs k) nearF (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul az Fzero (abs_nonneg _) (by positivity)
  have final := (le_div_iff₀ hbudget).mp htη
  dsimp [budget] at final
  nlinarith only [err,h₁,h₂,final,ht.le]

theorem adiabatic_of_universalCorrector : AveragingImplicationStatement := by
  intro U A hA T M η hT hM hη
  simpa only [map_eq_orbit hA] using
    adiabatic_map U next local_estimate transport A hA (phase_step A hA) T M η hT hM hη

example : type_of% adiabatic_of_universalCorrector = AveragingImplicationStatement := rfl
#print axioms adiabatic_of_universalCorrector

end EoS.R3.Action

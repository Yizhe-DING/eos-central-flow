module

public import EoS.R4NoiseSharpStatement
public import EoS.R4Witnesses

@[expose] public section
noncomputable section
namespace EoS.R4.NoisyAction
open EoS.R3.Action EoS.R4.Action Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff

/-- Smooth scalar member with the specified tilt. -/
def scalarMember : R4.Data := { confMember with
  h := fun p => -p.1
  smoothH := contDiff_fst.neg }

theorem sharp_is_A3 (δ : ℝ) (hd : 0<δ) (p : X) :
    rawSharp δ p = R4.physical scalarMember (δ^2) ⟨p.1,p.2,0⟩ := by
  have ds : R4.slope scalarMember 0=1 := by
    have d := ((hasDerivAt_id (0:ℝ)).const_add 2).add ((hasDerivAt_id (0:ℝ)).pow 2)
    change deriv (fun r : ℝ => 2+r+r^2) 0=1
    have hh : HasDerivAt (fun r : ℝ => 2+r+r^2) _ 0 := d
    rw [hh.deriv]; norm_num
  have dh : R4.normalH scalarMember 0 = -1 := by
    exact (hasDerivAt_neg (0:ℝ)).deriv
  simp only [R4.physical,ds,dh,neg_one_mul,neg_neg,one_pow,Real.sqrt_sq hd.le,rawSharp,envF]
  congr 3
  change ((p.2+p.2^2)/δ)^2=((2+p.2+p.2^2-2)/δ)^2
  ring

private theorem sharp_scaled (δ : ℝ) (hd : 0<δ) (p : X) :
    rawSharp δ (δ*p.1,δ*p.2)= envF 1 (Real.log p.1) (p.2+δ*p.2^2) := by
  have x : |δ*p.1|/δ=|p.1| := by rw [abs_mul,abs_of_pos hd,mul_div_cancel_left₀ _ hd.ne']
  have u : (δ*p.2+(δ*p.2)^2)/δ=p.2+δ*p.2^2 := by field_simp
  rw [rawSharp,x,u,Real.log_abs]

private theorem sharp_close (H : ℝ) (hH : 0≤H) :
    ∃ B : ℝ, 1≤B ∧ ∀ t p, 0≤t → t≤1/B → oscArea p≤H →
    |envF 1 (Real.log p.1) (p.2+t*p.2^2)-oscArea p| ≤ B*t := by
  obtain ⟨K,_,coerce⟩ := area_coercive 1 (le_refl _) H hH
  let g (w : ℝ × X) := envF 1 w.2.1 (w.2.2+w.1*w.2.2^2) - envF 1 w.2.1 w.2.2
  have pull {f : (ℝ × X) → X} (sm : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun w => envF 1 (f w).1 (f w).2) := by
    rw [←contDiffOn_univ]
    change ContDiffOn ℝ ∞ (phaseArea ∘ fun w => ((1:ℝ),f w)) univ
    have sm₁ : ContDiffOn ℝ ∞ (fun w => ((1:ℝ),f w)) univ := (contDiff_const.prodMk sm).contDiffOn
    exact physical_differentials.1.comp sm₁ (fun _ _ => by change (0:ℝ)<1; norm_num)
  have gs : ContDiff ℝ ∞ g :=
    (pull (f:=fun w => (w.2.1,w.2.2+w.1*w.2.2^2)) (by fun_prop)).sub (pull contDiff_snd)
  let box : Set X := Icc (-K,-K) (K,K)
  obtain ⟨B,hB,law⟩ := compact_flat isOpen_univ (K:=box) isCompact_Icc
    (fun _ _ => mem_univ _) gs.contDiffOn 1 (by
      intro p _ j hj; obtain rfl : j=0 := by omega
      simp [timeJet,g])
  refine ⟨B,hB,?_⟩
  intro t p ht ht' cap
  obtain ⟨l,u⟩ := coerce 1 (Real.log p.1) p.2 (by norm_num) (le_refl _) cap
  have inn : (Real.log p.1,p.2) ∈ box :=
    ⟨⟨(abs_le.mp l).1,(abs_le.mp u).1⟩,(abs_le.mp l).2,(abs_le.mp u).2⟩
  simpa only [g,pow_one,oscArea,frame,phaseArea] using (law t _ ht ht' inn).2

theorem sharp_weak_law : SharpWeakLaw := by
  intro T M η hT hM hη
  have pos : 0<η/2 := by positivity
  obtain ⟨C,m,hC,hm,law⟩ := weak_action_law T M (η/2) hT hM pos
  obtain ⟨U,hU,seed⟩ := seed_F_bound M hM
  obtain ⟨B,hB,near⟩ := sharp_close (U+η/2) (by linarith)
  have bp : 0<B := by linarith
  let ρ := min (1/B) (η/2/B)
  have rp : 0<ρ := lt_min (by positivity) (div_pos pos bp)
  refine ⟨C,min m (ρ^2),hC,lt_min hm (sq_pos_of_pos rp),?_⟩
  intro ε ν E a he he' hn hne hE hEM ha k hk
  let δ := Real.sqrt ε
  let τ := ν/δ
  let I₀ := oscArea (a,0)
  have dp : 0<δ := Real.sqrt_pos.mpr he
  have d2 : δ^2=ε := Real.sq_sqrt he.le
  have dt : δ*τ=ν := by dsimp [τ]; field_simp
  have dm : δ≤ρ := Real.sqrt_le_iff.mpr ⟨rp.le,he'.trans (min_le_right _ _)⟩
  have small : B*δ≤η/2 := by linarith only [(le_div_iff₀ bp).mp (dm.trans (min_le_right _ _))]
  have start : rawSharp δ (δ*a,0)=I₀ := by
    simpa [I₀,oscArea,frame,phaseArea] using sharp_scaled δ dp (a,0)
  have seedcap : |I₀|≤U := by
    have l : Real.log a= -E := by rw [←Real.log_abs,ha,Real.log_exp]
    simpa [I₀,oscArea,frame,phaseArea,l] using seed E hE hEM
  have inc : sharpExits ε ν a η k ⊆ exits δ τ I₀ (η/2) k (a,0) := by
    intro innov hw
    obtain ⟨j,hj,exitj⟩ := hw
    refine ⟨j,hj,?_⟩
    let p := sampled δ τ j (a,0) innov
    have eq := raw_path_coupling δ τ j (a,0) innov
    simp only [mul_zero,d2,dt] at eq
    change (rawSampled ε ν j (δ*a,0) innov).1=0 ∨ η ≤ |rawSharp δ (rawSampled ε ν j (δ*a,0) innov)-rawSharp δ (δ*a,0)| at exitj
    rw [eq,start,sharp_scaled δ dp] at exitj
    change δ*p.1=0 ∨ η ≤ |envF 1 (Real.log p.1) (p.2+δ*p.2^2)-I₀| at exitj
    change p.1=0 ∨ η/2≤|oscArea p-I₀|
    rcases exitj with h|h
    · exact Or.inl ((mul_eq_zero.mp h).resolve_left dp.ne')
    · apply Or.inr
      by_contra! hsmall
      have cap : oscArea p≤U+η/2 := by linarith only [hsmall,le_abs_self (oscArea p-I₀),le_abs_self I₀,seedcap]
      have one := near δ p dp.le (dm.trans (min_le_left _ _)) cap
      have tri := abs_sub_le (envF 1 (Real.log p.1) (p.2+δ*p.2^2)) (oscArea p) I₀
      linarith only [small,one,tri,hsmall,h]
  apply (measure_mono inc).trans
  rw [risk_is_exit_probability]
  exact law ε ν E a he (he'.trans (min_le_left _ _)) hn hne hE hEM ha k hk

theorem sharp_instance : ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ ε : ℝ, 0<ε → ε≤μ → ε≤1 →
    ∀ k : ℕ, (k:ℝ)*ε≤1 → streamLaw k (sharpExits ε (ε^2) 1 1 k) ≤ ENNReal.ofReal (C*(Real.sqrt ε+ε^2)) := by
  obtain ⟨C,μ,hc,hm,law⟩ := sharp_weak_law 1 0 1 (by norm_num) (le_refl _) (by norm_num)
  refine ⟨C,μ,hc,hm,?_⟩
  intro ε he he' h1 k hk
  have hn : ε^2 ≤ ε := by nlinarith only [mul_le_mul_of_nonneg_left h1 he.le]
  have v := law ε (ε^2) 0 1 he he' (sq_nonneg _) hn (le_refl _) (le_refl _) (by norm_num) k hk
  have eq : ε^2/ε=ε := (div_eq_iff he.ne').mpr (by ring)
  simpa only [eq] using v

example : type_of% sharp_weak_law = SharpWeakLaw := rfl
#print axioms sharp_weak_law
#print axioms sharp_instance
#print axioms sharp_is_A3
end EoS.R4.NoisyAction

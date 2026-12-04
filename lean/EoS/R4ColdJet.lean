module

public import EoS.R4ColdChart
public import EoS.R4ActionTaylor
@[expose] public section
noncomputable section
namespace EoS.R4.Cold

open Set Filter
open scoped ContDiff Topology

theorem energy_first (D : Data) (p : Ratios) : HasDerivAt (fun t => energyJet D (t,p)) 0 0 := by
  let T := hasDerivAt_id (0:ℝ)
  let eqD (g : Chart → ℝ) (s : ContDiff ℝ ∞ g) :=
    (s.differentiable (by simp) (0,p)).hasFDerivAt.comp_hasDerivAt 0 (T.prodMk (hasDerivAt_const _ p))
  let m := T.mul (eqD _ (rate_smooth D))
  let l := (eqD _ (mult_smooth D)).log (by simp : mult D ((id (0:ℝ)),p) ≠ 0)
  let r := eqD _ (r_smooth D)
  let b := eqD _ ((beta_smooth D).comp (nz_smooth D))
  let c := eqD _ ((cubic_smooth D).comp (nz_smooth D))
  let g := eqD _ (g_smooth D)
  let nr := (T.mul_const (p 2)).mul r
  let nr2 := (((T.pow 2).mul_const (p 5)).mul (r.pow 2)).div_const 2
  let nx := (((m.const_mul 2).add (m.pow 2)).const_mul (p 4)).div_const 4
  let elog := (b.const_mul (p 3)).mul l
  let first := ((nr.add nr2).add nx).sub elog
  let q := ((c.mul (eqD _ (mult_smooth D))).mul g).add_const (cubic D (p 0)*g₀ D p)
  have final := first.add (((T.mul_const (p 1)).mul q).div_const 2)
  have dm : fderiv ℝ (mult D) (0,p) (1,0) = multRate D (0,p) := by
    have H := T.mul (eqD _ (rate_smooth D))
    have R := (eqD _ (mult_smooth D)).unique (H.const_add 1)
    simpa [Function.comp_def] using R
  convert final using 1 <;> try rfl
  dsimp only [T,id_eq,eqD,m,l,r,b,c,g,q,Function.comp_apply,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply]
  simp only [mult_zero, nextZ_zero,g_zero, Real.log_one,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,mul_zero,zero_mul,add_zero,zero_add,mul_one,one_mul,div_one,zero_div,
    dm,(rates_zero D p).1,(rates_zero D p).2.1, Nat.reduceSub, Nat.cast_ofNat,pow_one]
  unfold g₀
  ring

/-- All four estimates use the same compact set of ratio parameters.
The amplitude may pass through zero in the closure of this box. -/
theorem chart_bounds (D : Data) (K : Set Ratios) (compactK : IsCompact K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t p, 0≤t → t≤1/L → p∈K →
      0<mult D (t,p) ∧ |energyJet D (t,p)| ≤ L*t^2 ∧
      |rRate D (t,p)-rRate D (0,p)| ≤ L*t ∧
      |zRate D (t,p)-zRate D (0,p)| ≤ L*t ∧ |Real.log (mult D (t,p))| ≤ L := by
  let U := valid D
  have inside (p : Ratios) (_ : p∈K) : (0,p) ∈ U := by change 0<mult D (0,p); simp
  have op := valid_open D
  have flat (p : Ratios) (hp : p∈K) (j : ℕ) (hj : j<2) : Action.timeJet j (energyJet D) (0,p)=0 := by
    interval_cases j
    · exact energy_zero D p
    · exact (Action.timeJet_deriv op (energy_smooth D) 0 0 p (inside _ hp)).unique (energy_first D p)
  obtain ⟨H,hH,eH⟩ := Action.compact_flat op compactK inside (energy_smooth D) 2 flat
  have vary (g : Chart → ℝ) (sg : ContDiff ℝ ∞ g) :
      ∃ L : ℝ, 1 ≤ L ∧ ∀ t p, 0≤t → t≤1/L → p∈K → |g (t,p)-g (0,p)| ≤ L*t := by
    let d (w : Chart) := g w - g (0,w.2)
    have sd : ContDiff ℝ ∞ d := by unfold d; fun_prop
    obtain ⟨L,hL,law⟩ := Action.compact_flat op compactK inside sd.contDiffOn 1 (by
      intro p hp j hj; have h0 : j=0 := by omega
      subst j; simp [Action.timeJet,d])
    exact ⟨L,hL,fun t p ht ht' hp => by simpa [d] using (law t p ht ht' hp).2⟩
  obtain ⟨R,hR,eR⟩ := vary _ (r_smooth D)
  obtain ⟨Z,hZ,eZ⟩ := vary _ (z_smooth D)
  have sl := (mult_smooth D).contDiffOn.log (s:=valid D) (fun (w : Chart) (hw : w∈valid D) => (show 0<mult D w from hw).ne')
  obtain ⟨B,hB,eB⟩ := Action.compact_flat op compactK inside sl 0 (by omega)
  let L := max (max H R) (max Z B)
  have hL : H≤L := (le_max_left _ _).trans (le_max_left _ _)
  have rL : R≤L := (le_max_right _ _).trans (le_max_left _ _)
  have zL : Z≤L := (le_max_left _ _).trans (le_max_right _ _)
  have bL : B≤L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,hH.trans hL,?_⟩
  intro t p ht ht' hp
  have small {w : ℝ} (hh : 1≤w) (lo : w≤L) : t≤1/w :=
    ht'.trans (one_div_le_one_div_of_le (by linarith) lo)
  have eh := eH t p ht (small hH hL) hp
  refine ⟨eh.1,eh.2.trans (mul_le_mul_of_nonneg_right hL (sq_nonneg _)),
    (eR t p ht (small hR rL) hp).trans (mul_le_mul_of_nonneg_right rL ht),
    (eZ t p ht (small hZ zL) hp).trans (mul_le_mul_of_nonneg_right zL ht),?_⟩
  simpa only [pow_zero,mul_one] using ((eB t p ht (small hB bL) hp).2.trans
    (mul_le_mul_of_nonneg_right bL (show 0≤t^0 by positivity)))

end EoS.R4.Cold

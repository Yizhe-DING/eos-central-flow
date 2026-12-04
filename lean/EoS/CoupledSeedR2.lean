module

public import EoS.ClassACoupled
public import EoS.CoupledSeedR2Statement
public import EoS.SeedR2AllExcursion

@[expose] public section
noncomputable section
namespace EoS.Coupled
open EoS.ClassA (budget)

/-- The squared amplitudes telescope against the normal displacement. This
pays for the sum of the quartic tangential errors even for a depleted seed. -/
theorem coupled_seed : CoupledSeedStatement := by
  intro D T E ε x z₀ ht hE he hx hs hv
  let z := orbit D ε ⟨x,0,z₀⟩
  let B := budget T (1+2*E)
  let R := Real.sqrt (ε*B)
  have hB : 0 ≤ B := by dsimp [B,budget]; positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = ε*B := Real.sq_sqrt (mul_nonneg he.le hB)
  have hR1 : R ≤ 1 := by change ε*B ≤ _ at hs; nlinarith
  obtain ⟨hxn,_,hinit⟩ := ClassA.seed_data he hE hx
  have ub := coupled_tracking D T (1+2*E) ε ⟨x,0,z₀⟩ ht.le (by linarith) he hxn hinit hs
  have estimate (k : ℕ) (hk : k*ε ≤ T) : |(z k).x| ≤ R ∧ |(z k).y| ≤ R :=
    ⟨(ub.1 k hk).2.1,(ub.1 k hk).2.2.1⟩
  let v (k : ℕ) := ((z k).x,(z k).y)
  let d (k : ℕ) := slice D (z k).z
  have next (k : ℕ) : v (k+1) = ClassA.step (d k) ε (v k) := by
    change ((step D ε (z k)).x,(step D ε (z k)).y) = _
    rw [step_eq]
  have dy (k : ℕ) : (z (k+1)).y = (z k).y + ε - (z k).x^2/2 := by
    change (v (k+1)).2 = _
    rw [next, ClassA.step_eq]
  have dz (k : ℕ) : (z (k+1)).z = (z k).z + ε - (z k).x^4*deriv (D.psi (z k).x) (z k).z := by
    change (step D ε (z k)).z = _
    rw [step_eq]
  have cumulative (k : ℕ) (hk : (k:ℝ)*ε ≤ T) :
      |(z k).z-(z₀+k*ε)| ≤ R^2*(2*((k:ℝ)*ε-(z k).y)) := by
    induction k with
    | zero => simp [z,orbit]
    | succ k ih =>
      have hk0 : (k:ℝ)*ε ≤ T := by push_cast at hk; linarith
      have hxb := (estimate k hk0).1
      have hsq : (z k).x^2 ≤ R^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hxb 2
      have hx4 : (z k).x^4 ≤ R^2*(z k).x^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg (z k).x)]
      let corr := (z k).x^4 * deriv (D.psi (z k).x) (z k).z
      have hc : |corr| ≤ R^2*(z k).x^2 := by
        dsimp [corr]
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (z k).x^4)]
        exact (mul_le_mul_of_nonneg_left (D.tangential _ _ (hxb.trans hR1)) (by positivity)).trans
          (by simpa using hx4)
      rw [dy,dz,Nat.cast_succ]
      change |(z k).z+ε-corr-(z₀+(k+1:ℝ)*ε)| ≤ _
      rw [show (z k).z+ε-corr-(z₀+(k+1:ℝ)*ε) = ((z k).z-(z₀+k*ε))-corr by ring]
      have hnext := abs_sub ((z k).z-(z₀+k*ε)) corr
      linarith only [hnext,hc,ih hk0]
  constructor
  · intro k hk
    have H := cumulative k hk
    have hy := (estimate k hk).2
    have hb : (k:ℝ)*ε-(z k).y ≤ T+R := by linarith [(abs_le.mp hy).1]
    have refined : |(z k).z-(z₀+k*ε)| ≤ 2*R^2*(T+R) := by
      nlinarith only [H,mul_le_mul_of_nonneg_left hb (sq_nonneg R)]
    refine ⟨refined, ?_⟩
    have hsq : R^2 ≤ R := by nlinarith only [mul_nonneg hR (sub_nonneg.mpr hR1)]
    nlinarith only [hy,refined,mul_le_mul_of_nonneg_right hsq
      (show 0 ≤ T+R by linarith),hsq]
  · by_cases h : 1 ≤ E
    · obtain ⟨k,hk,hlo⟩ := ClassA.depleted_excursion d T E ε x v rfl next ht h he hx hs hv
      refine ⟨k,hk,?_⟩
      change _ ≤ (v k).2
      linarith [Real.sqrt_nonneg (ε*(1+E))]
    · exact ClassA.short_excursion d T E ε x v rfl next ht hE (le_of_not_ge h) he hx hs hv

/-- All input conditions hold for a loss with nonconstant tangential quartic
coefficient, nonzero cubic, a positive horizon, and E = 1. -/
theorem coupled_seed_witness :
    ∃ ε x : ℝ, 0 < ε ∧ |x| = Real.sqrt ε * Real.exp (-1) ∧
      ε*budget 1 (1+2*1) ≤ 1/65536 ∧ Real.sqrt (ε*(1+1)) ≤ 1 ∧
      ∃ k : ℕ, (k:ℝ)*ε ≤ 1 ∧
        Real.sqrt (ε*(1+1))/1024 ≤ (orbit exampleCoeff ε ⟨x,0,0⟩ k).y := by
  obtain ⟨ε,x,he,hx,hs,hv,_⟩ := ClassA.seed_witness
  exact ⟨ε,x,he,hx,hs,hv,(coupled_seed exampleCoeff 1 1 ε x 0
    (by norm_num) (by norm_num) he hx hs hv).2⟩

end EoS.Coupled

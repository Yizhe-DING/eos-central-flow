module

public import EoS.CoupledSeedR2

@[expose] public section
noncomputable section
namespace EoS.Coupled
open Filter Topology

/-- Subexponential seed depletion implies uniform tracking on every fixed
positive horizon, with a matching excursion on the same horizon. -/
theorem coupled_seed_limit (D : Coeff) (T z₀ : ℝ) (ε E x : ℕ → ℝ)
    (ht : 0 < T) (he : ∀ n, 0 < ε n) (hE : ∀ n, 0 ≤ E n)
    (hx : ∀ n, |x n| = Real.sqrt (ε n)*Real.exp (-E n))
    (hlim : Tendsto (fun n => ε n*(1+E n)) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      let z := orbit D (ε n) ⟨x n,0,z₀⟩
      (∀ k : ℕ, (k:ℝ)*ε n ≤ T →
        |(z k).y| + |(z k).z-(z₀+k*ε n)| < δ) ∧
      ∃ k : ℕ, (k:ℝ)*ε n ≤ T ∧ Real.sqrt (ε n*(1+E n))/1024 ≤ (z k).y := by
  let C := 152*Real.exp (512*(3*T+4))
  let cost := fun n => ε n*ClassA.budget T (1+2*E n)
  have hc (n : ℕ) : 0 ≤ cost n := by
    have := he n
    have := hE n
    dsimp [cost,ClassA.budget]
    positivity
  have hb (n : ℕ) : cost n ≤ C*(ε n*(1+E n)) := by
    dsimp [cost,C,ClassA.budget]
    nlinarith only [mul_nonneg (hE n) (mul_pos (he n) (Real.exp_pos (512*(3*T+4)))).le]
  have costLim : Tendsto cost atTop (𝓝 0) :=
    squeeze_zero hc hb (by simpa using hlim.const_mul C)
  have radiusLim : Tendsto (fun n => Real.sqrt (ε n*(1+E n))) atTop (𝓝 0) := by
    simpa using hlim.sqrt
  have totalLim : Tendsto (fun n => (3+2*T)*Real.sqrt (cost n)) atTop (𝓝 0) := by
    simpa using costLim.sqrt.const_mul (3+2*T)
  intro δ hδ
  filter_upwards [costLim.eventually_lt_const (show (0:ℝ) < 1/65536 by norm_num),
    radiusLim.eventually_lt_const ht, totalLim.eventually_lt_const hδ] with n small cap err
  have H := coupled_seed D T (E n) (ε n) (x n) z₀ ht (hE n) (he n) (hx n) small.le cap.le
  exact ⟨fun k hk => ((H.1 k hk).2).trans_lt err,H.2⟩

/-- The nonzero cubic, tangentially varying example with εₙ=1/(n+1)
and Eₙ=0 realizes the sequence hypotheses of the limit corollary. -/
theorem coupled_seed_limit_witness (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      let ε : ℝ := 1/((n:ℝ)+1)
      let z := orbit exampleCoeff ε ⟨Real.sqrt ε,0,0⟩
      (∀ k : ℕ, (k:ℝ)*ε ≤ 1 → |(z k).y| + |(z k).z-k*ε| < δ) ∧
      ∃ k : ℕ, (k:ℝ)*ε ≤ 1 ∧ Real.sqrt ε/1024 ≤ (z k).y := by
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have h := coupled_seed_limit exampleCoeff 1 0 ε (fun _ => 0) (fun n => Real.sqrt (ε n))
    (by norm_num) he (fun _ => le_rfl) (fun n => by simp)
    (by simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) δ hδ
  simpa [ε] using h

#print axioms coupled_seed_limit
end EoS.Coupled

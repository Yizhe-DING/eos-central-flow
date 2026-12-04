module

public import EoS.ClassAOrbit
public import EoS.ClassAExcursion

@[expose] public section
noncomputable section
namespace EoS.ClassA

theorem seed_data {ε x E : ℝ} (he : 0 < ε) (hE : 0 ≤ E)
    (hx : |x| = Real.sqrt ε * Real.exp (-E)) :
    x ≠ 0 ∧ q ε x = Real.exp (-(2*E)) ∧
    (0:ℝ)^2/ε + q ε x + |Real.log (q ε x)| ≤ 1+2*E := by
  have hxpos : 0 < |x| := by rw [hx]; positivity
  have heq : q ε x = Real.exp (-(2*E)) := by
    unfold q
    rw [← sq_abs, hx, mul_pow, Real.sq_sqrt he.le, sq, ← Real.exp_add,
      show -E + -E = -(2*E) by ring, mul_div_cancel_left₀ _ he.ne']
  refine ⟨abs_pos.mp hxpos,heq,?_⟩
  rw [heq,Real.log_exp,abs_of_nonpos (by linarith)]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,zero_add]
  linarith [Real.exp_le_one_iff.mpr (show -(2*E) ≤ 0 by linarith)]

theorem seed_excursion : SeedExcursionStatement := by
  intro D T E ε x ht hE he hx hs hv
  obtain ⟨hn,_,hi⟩ := seed_data he (by linarith : 0 ≤ E) hx
  have ub := boundary_tracking D T (1+2*E) ε x 0 ht.le (by linarith) he hn hi hs
  exact ⟨fun k hk => (ub.1 k hk).2.2,seed_excursion_lower D T E ε x ht hE he hx hs hv⟩

theorem seed_witness :
    ∃ ε x : ℝ, 0 < ε ∧ |x| = Real.sqrt ε * Real.exp (-1) ∧
      ε*budget 1 (1+2*1) ≤ 1/65536 ∧ Real.sqrt (ε*(1+1)) ≤ 1 ∧
      ∃ k : ℕ, k*ε ≤ 1 ∧ Real.sqrt (ε*(1+1))/64 ≤ (orbit exampleCoeff ε x 0 k).2 := by
  let B := budget 1 (1+2*1)
  have hB : 0 < B := by dsimp [B,budget]; positivity
  let ε := 1/(65536*(1+B))
  have he : 0 < ε := by dsimp [ε]; positivity
  have hid : ε*(1+B)=1/65536 := by dsimp [ε]; field_simp
  have hs : ε*B ≤ 1/65536 := by linarith only [hid,he]
  have hv : Real.sqrt (ε*(1+1)) ≤ 1 := by
    apply Real.sqrt_le_iff.mpr; constructor
    · norm_num
    · nlinarith only [hid, mul_nonneg he.le hB.le]
  let x := Real.sqrt ε * Real.exp (-1)
  have hx : |x| = Real.sqrt ε * Real.exp (-1) := abs_of_pos (by dsimp [x]; positivity)
  exact ⟨ε,x,he,hx,hs,hv,(seed_excursion exampleCoeff 1 1 ε x (by norm_num) le_rfl he hx hs hv).2⟩

end EoS.ClassA

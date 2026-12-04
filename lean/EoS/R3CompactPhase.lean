module

public import EoS.R3Boundary

@[expose] public section
noncomputable section
namespace EoS.R3

theorem compact_map_phase (F : (ℝ → ℝ) → ℝ → Sliding.Point → Sliding.Point)
    (hloc : LocalFor F) (htrans : TransportFor F) : ∀ A, Good A → ∀ T : ℝ, 0 ≤ T → ∀ M : ℝ, 0 ≤ M →
    ∃ K : ℝ, 0 < K ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x₀ : ℝ, 0 < ε → ε ≤ μ →
      0 ≤ E → E ≤ M → |x₀| = Real.sqrt ε * Real.exp (-E) →
      ∀ k : ℕ, (k:ℝ)*ε ≤ T →
      let p := mapOrbit F A ε x₀ k
      p.x ≠ 0 ∧ |Real.log (|p.x|/Real.sqrt ε)| ≤ K ∧ |p.r/Real.sqrt ε| ≤ K ∧
        |1+p.z| ≤ K ∧ 1/2 ≤ 1+p.z := by
  intro A hA T ht M hm
  obtain ⟨μ,hμ,budget⟩ := tracking_map_budget F hloc htrans A hA T ht
  let N := 1024*(T+4)^2*(1+M)
  have hN : 1 ≤ N := by
    have hc : 1 ≤ (T+4)^2 := by nlinarith [sq_nonneg T]
    dsimp [N]; nlinarith only [mul_le_mul hc (show 1 ≤ 1+M by linarith) (by norm_num : (0:ℝ) ≤ 1)
      (sq_nonneg (T+4))]
  let K := N+T+4*(1+M)+8
  refine ⟨K,by dsimp [K]; linarith, min (μ/(1+M)) (1/(64*N)), lt_min (by positivity) (by positivity),?_⟩
  intro ε E x he he' hE hEM hseed k hk
  let p := mapOrbit F A ε x k
  have hes : ε*(1+E) ≤ μ := (mul_le_mul_of_nonneg_left (by linarith : 1+E ≤ 1+M) he.le).trans
    ((le_div_iff₀ (by linarith : 0 < 1+M)).mp (he'.trans (min_le_left _ _)))
  obtain ⟨hn, hu, hp, hz⟩ := (budget ε E x he hE hseed hes k hk).2
  change ε+p.x^2+p.r^2 ≤ _ at hu
  change power A ε p ≤ _ at hp
  change |p.z-(k:ℝ)*ε| ≤ 1/4 at hz
  change p.x ≠ 0 at hn
  have htime : 0 ≤ (k:ℝ)*ε := by positivity
  have hb : 1/2 ≤ 1+p.z := by linarith [(abs_le.mp hz).1]
  have hNε : ε+p.x^2+p.r^2 ≤ N*ε := by
    dsimp [N]; nlinarith only [hu,mul_nonneg (mul_nonneg (sq_nonneg (T+4)) he.le) (sub_nonneg.mpr hEM)]
  have heN := (le_div_iff₀ (by positivity : 0 < 64*N)).mp (he'.trans (min_le_right _ _))
  have hr : |p.r| ≤ 1/8 := abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith only [hNε,heN,he.le,sq_nonneg p.x]) (by norm_num))
  have hprod : |A p.z*p.r| ≤ 1/4 := by
    rw [abs_mul, abs_of_nonneg (by linarith [(hA.2 p.z).1] : 0 ≤ A p.z)]
    exact (mul_le_mul (hA.2 p.z).2.1 hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨hl,hh⟩ := abs_le.mp hprod
  have hnum : -(ε/8) ≤ (p.r^2/2+p.x^2/4-A p.z*p.r*(ε*(1+p.z)-p.x^2/2)/2+
      A p.z*p.r^3/6)/(1+p.z) := by
    apply (le_div_iff₀ (by linarith)).mpr
    nlinarith only [mul_nonneg (sq_nonneg p.r) (show 0 ≤ A p.z*p.r+1/4 by linarith),
      mul_nonneg (sq_nonneg p.x) (show 0 ≤ A p.z*p.r+1/4 by linarith),
      mul_nonneg (mul_nonneg he.le (show 0 ≤ 1+p.z by linarith)) (show 0 ≤ 1/4-A p.z*p.r by linarith),
      sq_nonneg p.r,sq_nonneg p.x]
  have hδ := Real.sqrt_pos.mpr he
  have hw : 0 < |p.x|/Real.sqrt ε := div_pos (abs_pos.mpr hn) hδ
  have hq : (|p.x|/Real.sqrt ε)^2 = p.x^2/ε := by rw [div_pow,sq_abs,Real.sq_sqrt he.le]
  have logq : Real.log (p.x^2/ε) = 2*Real.log (|p.x|/Real.sqrt ε) := by rw [← hq, Real.log_pow]; norm_num
  unfold power at hp
  rw [logq] at hp
  have hbase : ε*(-(2*(1+E)+1/8)) ≤ ε*Real.log (|p.x|/Real.sqrt ε) := by linarith only [hp,hnum]
  have hupp := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_ne_zero hn) he)
  rw [logq] at hupp
  have hxq : p.x^2/ε ≤ N := (div_le_iff₀ he).mpr (by linarith [sq_nonneg p.r])
  have hur : (p.r/Real.sqrt ε)^2 ≤ N := by
    rw [div_pow, Real.sq_sqrt he.le]
    apply (div_le_iff₀ he).mpr
    linarith [sq_nonneg p.x]
  have hK : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨hn, abs_le.mpr ⟨?_,?_⟩,abs_le.mpr (abs_le_of_sq_le_sq' ?_ (by linarith)), ?_,hb⟩
  · have := (mul_le_mul_iff_right₀ he).mp hbase
    dsimp [K]; linarith
  · dsimp [K]; linarith
  · have hNK : N ≤ K := by dsimp [K]; linarith
    nlinarith only [hur,hNK,mul_nonneg (show 0 ≤ K by linarith) (show 0 ≤ K-1 by linarith)]
  · rw [abs_of_nonneg (by linarith)]
    dsimp [K]; linarith [(abs_le.mp hz).2]

theorem compact_phase : ∀ A, Good A → ∀ T : ℝ, 0 ≤ T → ∀ M : ℝ, 0 ≤ M →
    ∃ K : ℝ, 0 < K ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x₀ : ℝ, 0 < ε → ε ≤ μ →
      0 ≤ E → E ≤ M → |x₀| = Real.sqrt ε * Real.exp (-E) →
      ∀ k : ℕ, (k:ℝ)*ε ≤ T →
      let p := orbit A ε x₀ k
      p.x ≠ 0 ∧ |Real.log (|p.x|/Real.sqrt ε)| ≤ K ∧ |p.r/Real.sqrt ε| ≤ K ∧
        |1+p.z| ≤ K ∧ 1/2 ≤ 1+p.z := by
  intro A hA T ht M hm
  simpa only [map_eq_orbit hA] using compact_map_phase next local_estimate transport A hA T ht M hm

end EoS.R3

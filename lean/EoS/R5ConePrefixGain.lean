module
public import EoS.R5ConeRateIntegral

/-! Goal: replace pair drift factors by exact central-flow interval gains.
Progress: independent global gain cap and cubic local ratio error.
Next: propagate corrected action on each controlled prefix. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Confinement
open Flat (Vec)
open Set MeasureTheory
variable {m q : ℕ}

def gain (D : Data m q) (Y : ℝ → Vec m) (t : ℝ) :=
  Real.exp (∫ u in (0:ℝ)..t, kappa D (Y u))

@[simp] theorem gain_zero (D : Data m q) (Y : ℝ → Vec m) : gain D Y 0 = 1 := by simp [gain]

private theorem integral_bound (D : Data m q) {K : Set (Vec m)} {Y : ℝ → Vec m} {M t s T : ℝ}
    (cap : ∀ y∈K, |kappa D y|≤M) (inK : ∀ t∈Icc 0 T, Y t∈K)
    (ht : t∈Icc 0 T) (hs : s∈Icc 0 T) :
    |∫ u in t..s, kappa D (Y u)|≤M*|s-t| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun u => kappa D (Y u))
    (fun u hu => cap _ (inK u (uIcc_subset_Icc ht hs (uIoc_subset_uIcc hu))))

/-- Choose the gain bound before the action cap or the phase box. -/
theorem gain_bounds (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ regular D)
    {Y : ℝ → Vec m} {T : ℝ} (hT : 0≤T) (inK : ∀ t∈Icc 0 T, Y t∈K) :
    ∃ G : ℝ, 1≤G ∧ ∀ t∈Icc 0 T, 1/G≤gain D Y t ∧ gain D Y t≤G := by
  obtain ⟨_,M,hM,_,cap⟩ := rate_bounds D hk sub
  refine ⟨Real.exp (M*T),Real.one_le_exp (mul_nonneg hM.le hT),?_⟩
  intro t ht
  have b := integral_bound D cap inK (left_mem_Icc.mpr hT) ht
  rw [sub_zero,abs_of_nonneg ht.1] at b
  have est := abs_le.mp (b.trans (mul_le_mul_of_nonneg_left ht.2 hM.le))
  exact ⟨by rw [one_div,←Real.exp_neg]; exact Real.exp_le_exp.mpr est.1,Real.exp_le_exp.mpr est.2⟩

theorem gain_comparison (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ regular D)
    {Y : ℝ → Vec m} {T : ℝ} (hT : 0≤T) (flow : Flow D T Y) (inK : ∀ t∈Icc 0 T, Y t∈K)
    {X : ℝ} (hX : 0≤X) : ∃ J : ℝ, 0<J ∧ ∀ δ, 0<δ → δ≤1 →
      (δ^2≤T → |gain D Y (δ^2)-1|≤J*δ) ∧
      ∀ t y, 0≤t → t+2*δ^2≤T → y∈K → ‖y-Y t‖≤X*δ →
        |gain D Y (t+2*δ^2)/gain D Y t - Real.exp (2*δ^2*kappa D y)|≤J*δ^3 := by
  obtain ⟨L,M,hM,lip,cap⟩ := rate_bounds D hk sub
  obtain ⟨V,_,_,speed,_⟩ := Covariance.flow_bounds D hT flow
  let f (u : ℝ) := kappa D (Y u)
  have cf : ContinuousOn f (Icc 0 T) := lip.continuousOn.comp speed.continuousOn inK
  have ie {s t : ℝ} (hs : s∈Icc 0 T) (ht : t∈Icc 0 T) : IntervalIntegrable f volume s t :=
    (cf.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have zero : (0:ℝ)∈Icc 0 T := left_mem_Icc.mpr hT
  let S := Icc (-(2*M)) (2*M)
  obtain ⟨P,ep⟩ := (Real.contDiff_exp (n:=1)).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_Icc (-(2*M)) (2*M)) isCompact_Icc
  let J := 1+(P:ℝ)*M+2*(P:ℝ)*L*(X+2*(V:ℝ))
  have pM : (P:ℝ)*M≤J := by dsimp [J]; nlinarith only [mul_nonneg (by positivity : 0≤2*(P:ℝ)*L) (by positivity : 0≤X+2*(V:ℝ))]
  have pL : 2*(P:ℝ)*L*(X+2*(V:ℝ))≤J := by dsimp [J]; linarith [mul_nonneg P.coe_nonneg hM.le]
  refine ⟨J,by dsimp [J]; positivity,?_⟩
  intro δ hd d1
  have sq := sq_nonneg δ
  have d2 : δ^2≤δ := by nlinarith only [mul_le_mul_of_nonneg_left d1 hd.le]
  constructor
  · intro et
    have bd := integral_bound D cap inK zero ⟨sq,et⟩
    rw [sub_zero,abs_of_nonneg sq] at bd
    have mh := mul_le_mul_of_nonneg_left (d2.trans d1) hM.le
    have s : (∫ u in (0:ℝ)..δ^2, f u) ∈ S := abs_le.mp (bd.trans (by nlinarith only [mh,hM.le]))
    have e := ep.norm_sub_le s (show (0:ℝ)∈S by dsimp [S]; constructor <;> linarith)
    simp only [Real.exp_zero,sub_zero,Real.norm_eq_abs] at e
    exact e.trans (by nlinarith only [mul_le_mul_of_nonneg_left bd P.coe_nonneg,
      mul_le_mul_of_nonneg_left d2 (mul_nonneg P.coe_nonneg hM.le),mul_le_mul_of_nonneg_right pM hd.le])
  · intro t y ht hend hy track
    have ti : t∈Icc 0 T := ⟨ht,by linarith⟩
    have tnext : t+2*δ^2∈Icc 0 T := ⟨by linarith,hend⟩
    let h := 2*δ^2
    have h0 : 0≤h := by dsimp [h]; positivity
    have g : gain D Y (t+h)/gain D Y t = Real.exp (∫ u in t..(t+h), f u) := by
      rw [gain,gain,←Real.exp_sub]
      have eq := intervalIntegral.integral_add_adjacent_intervals (ie zero ti) (ie ti tnext)
      congr 1
      change (∫ u in (0:ℝ)..(t+h), f u)-(∫ u in (0:ℝ)..t, f u) = _
      linarith only [eq]
    rw [g]
    have i := integral_bound D cap inK ti tnext
    rw [add_sub_cancel_left,abs_of_nonneg h0] at i
    have b1 : (∫ u in t..(t+h), f u)∈S := abs_le.mp (i.trans
      (by nlinarith only [mul_le_mul_of_nonneg_left (d2.trans d1) hM.le]))
    have b2 : h*kappa D y∈S := by
      apply abs_le.mp
      rw [abs_mul,abs_of_nonneg h0]
      have mh := mul_le_mul_of_nonneg_left (d2.trans d1) hM.le
      exact (mul_le_mul_of_nonneg_left (cap y hy) h0).trans (by dsimp [h]; nlinarith only [mh])
    have e := ep.norm_sub_le b1 b2
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at e
    have est := rate_quadrature D inK lip speed hy ht h0 hend
    have vel := add_le_add track (mul_le_mul_of_nonneg_left (by dsimp [h]; linarith only [d2] : h≤2*δ) V.coe_nonneg)
    have total := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left vel L.coe_nonneg) h0) P.coe_nonneg
    change |Real.exp _-Real.exp (h*kappa D y)| ≤ _
    exact e.trans ((mul_le_mul_of_nonneg_left est P.coe_nonneg).trans (by
      dsimp only [h] at total ⊢
      nlinarith only [total,mul_le_mul_of_nonneg_right pL (pow_nonneg hd.le 3)]))

#print axioms gain_bounds
#print axioms gain_comparison
end EoS.R5.Cone.Confinement

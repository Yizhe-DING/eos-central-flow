module

public import EoS.R4GaussianRisk

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem prepend_meas : Measurable prepend := by
  apply Measurable.of_eval
  intro j
  cases j with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

instance law_probability (k : ℕ) : IsProbabilityMeasure (law k) := by
  induction k with
  | zero => change IsProbabilityMeasure (Measure.dirac _); infer_instance
  | succ n ih =>
    let _ := ih
    constructor
    simp [law,Measure.map_apply prepend_meas MeasurableSet.univ]

def bad (D : Data) (δ : ℝ) (Y : ℝ → ℝ) (E η : ℝ) (i : ℕ) (p : Point) :=
  p.x=0 ∨ η≤deviation D (δ^2) Y E ((i:ℝ)*δ^2) p

theorem risk_zero_good {D : Data} {δ ν : ℝ} {Y : ℝ → ℝ} {E η : ℝ} {i : ℕ}
    {p : Point} (h : ¬bad D δ Y E η i p) : risk D δ ν Y E η i 0 p=0 := by
  have eq : shiftedExit D δ ν Y E η i 0 p=∅ := by
    ext w
    simp [shiftedExit,raw,bad] at h ⊢
    exact h
  simp [risk,eq]

theorem risk_le_one (D : Data) (δ ν : ℝ) (Y : ℝ → ℝ) (E η : ℝ) (i n : ℕ) (p : Point) :
    risk D δ ν Y E η i n p≤1 := (measure_mono (subset_univ _)).trans_eq measure_univ

private theorem next_set {D : Data} {δ ν : ℝ} {Y : ℝ → ℝ} {E η : ℝ} {i n : ℕ}
    {p : Point} (h : ¬bad D δ Y E η i p) (g : ℝ) :
    Prod.mk g ⁻¹' (prepend ⁻¹' shiftedExit D δ ν Y E η i (n+1) p) =
      shiftedExit D δ ν Y E η (i+1) n (kick (gd D (δ^2) p) (ν*g)) := by
  ext w
  constructor
  · rintro ⟨j,hj,b⟩
    cases j with
    | zero => exact (h (by simpa only [Nat.add_zero,raw,bad] using b)).elim
    | succ j =>
      refine ⟨j,by omega,?_⟩
      simpa only [show i+(j+1)=i+1+j by omega,raw,prepend] using b
  · rintro ⟨j,hj,b⟩
    refine ⟨j+1,by omega,?_⟩
    simpa only [show i+(j+1)=i+1+j by omega,raw,prepend] using b

private theorem symmetric (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ g, f g ∂gaussianReal 0 1 =
    ∫⁻ g, (f g+f (-g))/2 ∂gaussianReal 0 1 := by
  let γ := gaussianReal 0 1
  have neg : γ.map (fun x : ℝ => -x)=γ := by simp [γ,gaussianReal_map_neg]
  have v := lintegral_map hf (by fun_prop : Measurable (fun x : ℝ => -x)) (μ:=γ)
  rw [neg] at v
  change _=∫⁻ (x : ℝ), f (-x) ∂γ at v
  change (∫⁻ g, f g ∂γ)=_
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (by norm_num),lintegral_add_left hf,←v,add_mul,←mul_add,ENNReal.inv_two_add_inv_two,mul_one]

theorem step_risk {D : Data} {δ ν : ℝ} {Y : ℝ → ℝ} {E η : ℝ} {i n : ℕ} {p : Point}
    (h : ¬bad D δ Y E η i p) (hm : MeasurableSet (shiftedExit D δ ν Y E η i (n+1) p)) :
    let f (g : ℝ) := risk D δ ν Y E η (i+1) n (kick (gd D (δ^2) p) (ν*g))
    risk D δ ν Y E η i (n+1) p = ∫⁻ g, (f g+f (-g))/2 ∂gaussianReal 0 1 := by
  dsimp only
  let B := shiftedExit D δ ν Y E η i (n+1) p
  let f (g : ℝ) := risk D δ ν Y E η (i+1) n (kick (gd D (δ^2) p) (ν*g))
  have eq (g : ℝ) : law n (Prod.mk g ⁻¹' (prepend ⁻¹' B))=f g := by rw [next_set h]; rfl
  have m := measurable_measure_prodMk_left (ν:=law n) (prepend_meas hm)
  change Measurable (fun g : ℝ => law n (Prod.mk g ⁻¹' (prepend ⁻¹' B))) at m
  have mf : Measurable f := by simpa only [eq] using m
  change law (n+1) B =_
  rw [law,Measure.map_apply prepend_meas hm,Measure.prod_apply (prepend_meas hm)]
  exact (lintegral_congr eq).trans (symmetric f mf)

private theorem mean_affine (A B x y : ℝ≥0∞) :
    (A*(x+B)+A*(y+B))/2 = A*((x+y)/2)+A*B := by
  simp only [div_eq_mul_inv]
  calc
    _ = A*((x+y)*2⁻¹)+A*B*(2⁻¹+2⁻¹) := by ring
    _ = _ := by rw [ENNReal.inv_two_add_inv_two,mul_one]

/-- Backward discrete Gronwall estimate, with an absorbing exit at each grid time.
The score only needs to satisfy the symmetric integral estimate below saturation. -/
theorem risk_iteration {D : Data} {δ ν : ℝ} {Y : ℝ → ℝ} {E η : ℝ} {k : ℕ}
    {A b : ℝ} (hA : 1≤A) (hb : 0≤b) (S : ℕ → Point → ℝ)
    (bounds : ∀ i p, 0≤S i p ∧ S i p≤1)
    (ous : ∀ i p, bad D δ Y E η i p → S i p=1)
    (meas : ∀ i n p, MeasurableSet (shiftedExit D δ ν Y E η i n p))
    (step : ∀ i<k, ∀ p : Point, S i p<1 →
      let f (g : ℝ) := S (i+1) (kick (gd D (δ^2) p) (ν*g))
      (∫⁻ g, (ENNReal.ofReal (f g)+ENNReal.ofReal (f (-g)))/2 ∂gaussianReal 0 1) ≤
        ENNReal.ofReal (A*S i p+b)) :
    ∀ n i, i+n≤k → ∀ p : Point,
      risk D δ ν Y E η i n p ≤ ENNReal.ofReal (A^n*(S i p+(n:ℝ)*b)) := by
  have ap : 0<A := zero_lt_one.trans_le hA
  have saturated (n i : ℕ) (p : Point) (u : S i p=1) :
      risk D δ ν Y E η i n p ≤ ENNReal.ofReal (A^n*(S i p+(n:ℝ)*b)) := by
    apply (risk_le_one ..).trans
    rw [←ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
    rw [u]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA)
      (by linarith only [mul_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) hb])
  intro n
  induction n with
  | zero =>
    intro i _ p
    by_cases h : bad D δ Y E η i p
    · exact saturated _ _ _ (ous _ _ h)
    · rw [risk_zero_good h]; exact bot_le
  | succ n ih =>
    intro i lim p
    by_cases sat : S i p=1
    · exact saturated _ _ _ sat
    have low : S i p<1 := (bounds i p).2.lt_of_ne sat
    have good : ¬bad D δ Y E η i p := fun h => sat (ous _ _ h)
    let w (g : ℝ) := kick (gd D (δ^2) p) (ν*g)
    let f (g : ℝ) := S (i+1) (w g)
    have fn (g : ℝ) : 0≤f g := (bounds _ _).1
    let B := ENNReal.ofReal ((n:ℝ)*b)
    let P := ENNReal.ofReal (A^n)
    have pn : P≠⊤ := ENNReal.ofReal_ne_top
    have bn : 0≤(n:ℝ)*b := by positivity
    have ind (g : ℝ) := ih (i+1) (by omega) (w g)
    have cv (g : ℝ) : risk D δ ν Y E η (i+1) n (w g) ≤ P*(ENNReal.ofReal (f g)+B) := by
      simpa only [P,B,f,ENNReal.ofReal_mul (pow_nonneg ap.le n), ENNReal.ofReal_add (fn g) bn] using ind g
    have st := step i (by omega) p low
    change (∫⁻ g, (ENNReal.ofReal (f g)+ENNReal.ofReal (f (-g)))/2 ∂gaussianReal 0 1)≤_ at st
    rw [step_risk good (meas _ _ _)]
    calc
      _ ≤ ∫⁻ g : ℝ, P*((ENNReal.ofReal (f g)+ENNReal.ofReal (f (-g)))/2)+P*B ∂gaussianReal 0 1 := by
        apply lintegral_mono
        intro g
        dsimp only
        rw [←mean_affine]
        gcongr <;> apply cv
      _ = P*(∫⁻ g : ℝ, (ENNReal.ofReal (f g)+ENNReal.ofReal (f (-g)))/2 ∂gaussianReal 0 1)+P*B := by
        rw [lintegral_add_right _ measurable_const,lintegral_const_mul' _ _ pn,lintegral_const]; simp
      _ ≤ P*ENNReal.ofReal (A*S i p+b)+P*B := by gcongr
      _ ≤ _ := by
        dsimp only [P,B]
        rw [←ENNReal.ofReal_mul (pow_nonneg ap.le n),←ENNReal.ofReal_mul (pow_nonneg ap.le n),
          ←ENNReal.ofReal_add (by positivity [((bounds i p).1)]) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [pow_succ,Nat.cast_succ]
        have bump := mul_le_mul_of_nonneg_right hA ((show 0≤(n:ℝ)*b+b by positivity))
        nlinarith only [mul_le_mul_of_nonneg_left bump (pow_nonneg ap.le n)]

end EoS.R4.Gauss

module
public import EoS.R5ConeRawGain

/-! Read the measured raw coordinate errors without restrictions on the
endpoints other than the estimates at the entrance to a pair. The rate in
the conclusion is the one at the physical footpoint. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric.Coordinates
open R3.Action R4.Action ConeAction.Pair Set Metric
open scoped ContDiff

theorem measured_pair_law : ∃ G : CircleState → ℝ, Taylor.Smooth G ∧
    ∀ {K : Set (State × ℝ)}, IsCompact K → (∀ x∈K, x.1 ∈ positiveStates) →
    (∀ x∈K, let p:=x.1; p .sharpHess*p .confinement+p .slope*x.2-p .slopeSpeed/p .slope = -p .tiltHess) →
    ∀ M : ℝ, 0≤M → ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ t θ p beta q beta', 0<t → t≤μ → 0≤θ → θ≤1 →
      (p,beta)∈K → |beta'-beta| ≤ M*t^2 →
      (∀ j, j ≠ .slope → j ≠ .confinement → j ≠ .logAmp → j ≠ .momentum → |q j-p j| ≤ M*t^2) →
      (∀ j : Fin 4, |q (measuredSlot j)-rawEndpoint t p beta 0 (measuredSlot j)|≤M*(t^3+t^2*θ)) →
      |corrected G t (normalize t beta' q)-Real.exp (2*drift p*t^2)*corrected G t (normalize t beta p)| ≤ C*(t^3+t^2*θ) := by
  obtain ⟨G,sG,law⟩ := family_pair
  refine ⟨G,sG,?_⟩
  intro K hk pos bal M hM
  let B := closedBall (0:State) M
  let S : Set Family := ((K ×ˢ (B ×ˢ Icc (-M) M)) ×ˢ (B ×ˢ Icc 0 1))
  have hs : IsCompact S := (hk.prod ((isCompact_closedBall _ _).prod isCompact_Icc)).prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  obtain ⟨L,μ,hL,hμ,raw_est⟩ := law hs (fun _ hx => ⟨pos _ hx.1.1,hx.2.2⟩) (fun _ hx => bal _ hx.1.1)
  obtain ⟨J,hJ,gain⟩ := gain_cubic sG hk pos
  refine ⟨L+J,min μ (1/J),by linarith,by positivity,?_⟩
  intro t θ p beta q beta' ht hsmall hθ h1 hp db ds dm
  let w := t^3+t^2*θ
  have hw : 0<w := by dsimp [w]; positivity
  have h2 := sq_pos_of_pos ht
  let r := (beta'-beta)/t^2
  let e (j : Slot) := match j with
    | .slope | .confinement | .logAmp | .momentum => 0
    | j => (q j-p j)/t^2
  have rd : beta+t^2*r=beta' := by dsimp [r]; field_simp [ht.ne']; ring
  have rb : |r| ≤ M := by rw [abs_div,abs_of_nonneg h2.le]; exact (div_le_iff₀ h2).mpr db
  have eb : e∈B := by
    change dist e 0 ≤ M
    rw [dist_zero_right,pi_norm_le_iff_of_nonneg hM]
    intro j
    cases j <;> first | simp only [e,Real.norm_eq_abs,abs_zero]; exact hM | (change |(_-_)/t^2|≤M; rw [abs_div,abs_of_nonneg h2.le]; exact (div_le_iff₀ h2).mpr (ds _ (by decide) (by decide) (by decide) (by decide)))
  let out := rawEndpoint t p beta e
  let n (j : Slot) := (q j-out j)/w
  have nb : n∈B := by
    change dist n 0 ≤ M
    rw [dist_zero_right,pi_norm_le_iff_of_nonneg hM]
    intro j
    change |(q j-out j)/w|≤M
    rw [abs_div,abs_of_nonneg hw.le]
    apply (div_le_iff₀ hw).mpr
    cases j
    case slope => exact dm 0
    case confinement => exact dm 1
    case logAmp => exact dm 2
    case momentum => exact dm 3
    all_goals
      have eq : ∀ v b : ℝ, v-(b+t^2*((v-b)/t^2))=0 := by intro v b; field_simp [ht.ne']; ring
      simp only [out,rawEndpoint,quad,e,mul_zero,add_zero,eq,abs_zero]
      exact mul_nonneg hM hw.le
  let x : Family := (((p,beta),e,r),n,θ)
  have inS : x∈S := ⟨⟨hp,eb,abs_le.mp rb⟩,nb,hθ,h1⟩
  have sq : supplied t x=q := by
    funext j
    change out j+w*((q j-out j)/w)=q j
    field_simp [hw.ne']; ring
  have oo : endState t x = normalize t beta' q := by change normalize t (beta+t^2*r) (supplied t x)=_; rw [rd,sq]
  have E := raw_est t x ht.le (hsmall.trans (min_le_left ..)) inS
  rw [oo] at E
  let i := normalize t beta p
  let o := normalize t beta' q
  change |corrected G t o-Real.exp (2*drift i*t^2)*corrected G t i| ≤ L*w at E
  have gainE := gain t (p,beta) ht.le (hsmall.trans (min_le_right ..)) hp
  change |(Real.exp (2*drift i*t^2)-Real.exp (2*drift p*t^2))*corrected G t i| ≤ J*t^3 at gainE
  change |corrected G t o-Real.exp (2*drift p*t^2)*corrected G t i| ≤ (L+J)*w
  rw [show corrected G t o-Real.exp (2*drift p*t^2)*corrected G t i =
    (corrected G t o-Real.exp (2*drift i*t^2)*corrected G t i)+
    (Real.exp (2*drift i*t^2)-Real.exp (2*drift p*t^2))*corrected G t i by ring]
  apply (abs_add_le ..).trans
  have low : t^3≤w := le_add_of_nonneg_right (mul_nonneg h2.le hθ)
  nlinarith only [E,gainE,mul_le_mul_of_nonneg_left low (zero_le_one.trans hJ)]

#print axioms measured_pair_law
end EoS.R5.ConeMetric.Coordinates

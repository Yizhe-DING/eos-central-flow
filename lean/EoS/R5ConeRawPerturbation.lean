module
public import EoS.R5ConeRawEndpoint
public import EoS.R5ConePairTransfer

/-! Stability of the raw-to-normalized pair under measured cubic defects and
a geometric entry transient. All Lipschitz bounds are on regular compact sets. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric.Coordinates
open R3.Action R4.Action ConeAction.Pair Set
open scoped ContDiff

theorem compact_smooth_lip {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set X} (hk : IsCompact K) {f : X → Y}
    (hf : ∀ x∈K, ContDiffAt ℝ ∞ f x) : ∃ L, LipschitzOnWith L f K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  intro x hx
  obtain ⟨L,V,mem,lip⟩ := ((hf x hx).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  exact ⟨L,V,mem_nhdsWithin_of_mem_nhds mem,lip⟩

private theorem normalized_lip {K : Set State} (hk : IsCompact K) (pos : ∀ p∈K, 0<p .slope)
    (M : ℝ) : ∃ L : NNReal, ∀ t∈Icc (0:ℝ) 1, ∀ v, |v| ≤ M → ∀ p∈K, ∀ q∈K,
    ‖normalize t v q-normalize t v p‖ ≤ L*‖q-p‖ := by
  let f (z : ℝ × (ℝ × State)) := normalize z.1 z.2.1 z.2.2
  let S := Icc (0:ℝ) 1 ×ˢ (Icc (-M) M ×ˢ K)
  obtain ⟨L,lip⟩ := compact_smooth_lip (isCompact_Icc.prod (isCompact_Icc.prod hk)) (f:=f) (by
    intro x hx
    have ev (i : Slot) : ContDiffAt ℝ ∞ (fun z : ℝ × (ℝ × State) => z.2.2 i) x := by fun_prop
    have nz := (pos _ hx.2.2).ne'
    have u := (ev .momentum).div (ev .slope) nz
    apply contDiffAt_pi.mpr
    intro i
    cases i <;> first | exact ev _ | exact (ev .slope).sub ((contDiffAt_fst.mul u).mul (ev .sharpHess)) | exact (ev .confinement).sub ((contDiffAt_fst.mul u).mul contDiffAt_snd.fst) | exact u.add (((contDiffAt_fst.mul (ev .sharpHess)).mul (u.pow 2)).div (contDiffAt_const.mul (ev .slope)) (mul_ne_zero (by norm_num) nz)))
  refine ⟨L,?_⟩
  intro t ht v hv p hp q hq
  have h := lip.norm_sub_le (x:=(t,v,q)) (y:=(t,v,p)) ⟨ht,abs_le.mp hv,hq⟩ ⟨ht,abs_le.mp hv,hp⟩
  simpa only [f,Prod.mk_sub_mk,sub_self,Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _),max_self] using h

/-- Read the four coordinate inequalities as a bound in the physical
slope, confinement, log amplitude and momentum product norm. -/
private theorem measured_le {p q : State} {c : ℝ} (h : ∀ i : Fin 4,
    |p (measuredSlot i)-q (measuredSlot i)| ≤ c) : ‖measured p-measured q‖ ≤ c := by
  change max |p .slope-q .slope| (max |p .confinement-q .confinement|
    (max |p .logAmp-q .logAmp| |p .momentum-q .momentum|)) ≤ c
  exact max_le (h 0) (max_le (h 1) (max_le (h 2) (h 3)))

private theorem measured_dom (p q : State) : ‖measured p-measured q‖ ≤ ‖p-q‖ := by
  apply measured_le
  intro i
  exact norm_le_pi_norm (p-q) _

/-- Relative to the pre-step state, the predicted slope and confinement move
by exactly 2δ² times their slow velocities. Bound the observed slow changes
without losing a power of δ to the fast log and momentum coordinates. -/
private theorem slow_bound {q p : State} {t C W : ℝ} (hC : 0 ≤ C)
    (hW : 0 ≤ W) (hw : |p .confSpeed| ≤ W) (ha : |p .slopeSpeed| ≤ W)
    (obs : ‖measured q-measured (endpoint t p)‖ ≤ C*t^2)
    (other : ∀ i, i ≠ .slope → i ≠ .confinement → i ≠ .logAmp → i ≠ .momentum →
      |q i-p i| ≤ W*t^2) : ‖slow q-slow p‖ ≤ (C+2*W)*t^2 := by
  have first : |q .slope-endpoint t p .slope| ≤ C*t^2 := (le_max_left ..).trans obs
  have second : |q .confinement-endpoint t p .confinement| ≤ C*t^2 :=
    (le_max_left ..).trans ((le_max_right ..).trans obs)
  have component (z x v : ℝ) (hv : |v| ≤ W) (h : |z-quad x 0 (2*v) t| ≤ C*t^2) :
      |z-x| ≤ (C+2*W)*t^2 := by
    have eq : z-x=(z-quad x 0 (2*v) t)+t^2*(2*v) := by dsimp [quad]; ring
    rw [eq]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith only [h,mul_le_mul_of_nonneg_left hv (sq_nonneg t)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  cases i
  case slope => exact component _ _ _ ha first
  case confinement => exact component _ _ _ hw second
  case logAmp | momentum => simp [slow]; positivity
  all_goals
    exact (other _ (by decide) (by decide) (by decide) (by decide)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t))

set_option maxHeartbeats 650000 in
/-- If the measured raw endpoint differs from the explicit physical polynomial
by O(δ³+δ²θ), the normalized corrected action obeys the two-step law with
that same error. K can be any regular compact box containing the displayed
states. Its size, and the bound on slow-coordinate changes, precede δ. -/
theorem raw_pair : ∃ G : CircleState → ℝ, Taylor.Smooth G ∧ ∀ {S : Set Params}, IsCompact S →
    (∀ x∈S, 0<x.1.1 .slope) →
    (∀ x∈S, let p:=x.1.1; p .sharpHess*p .confinement+p .slope*x.1.2-p .slopeSpeed/p .slope = -p .tiltHess) →
    ∀ {K : Set State}, IsCompact K → (∀ p∈K, 0<p .slope ∧ 0<p .confinement) →
    ∀ M : ℝ, 0≤M → ∃ C : ℝ, 1≤C ∧ ∀ t θ x q, 0≤t → t≤1/C → 0≤θ → θ≤1 → x∈S →
      let p := x.1.1
      let r := rawEndpoint t p x.1.2 x.2.1
      let v := x.1.2+t^2*x.2.2
      let i := normalize t x.1.2 p
      let o := normalize t v q
      |v| ≤ M → q∈K → r∈K → i∈K → o∈K → endpoint t i∈K →
      |p .confSpeed| ≤ M → |p .slopeSpeed| ≤ M →
      (∀ j, j ≠ .slope → j ≠ .confinement → j ≠ .logAmp → j ≠ .momentum → |q j-p j| ≤ M*t^2) →
      ‖q-r‖ ≤ M*(t^3+t^2*θ) →
      |corrected G t o-Real.exp (2*drift i*t^2)*corrected G t i| ≤ C*(t^3+t^2*θ) := by
  obtain ⟨G,sG,law⟩ := perturbed_pair
  refine ⟨G,sG,?_⟩
  intro S hs pos bal K hk safe M hM
  obtain ⟨J,hJ,comp⟩ := uniform_normalization hs pos bal
  obtain ⟨L,lip⟩ := normalized_lip hk (fun p hp => (safe p hp).1) M
  let B := L*M+J
  have bpos : 0 ≤ B := add_nonneg (mul_nonneg L.coe_nonneg hM) (zero_le_one.trans hJ)
  let W := 2*B+2*M
  have wpos : 0 ≤ W := by dsimp [W]; positivity
  obtain ⟨N,hN,rate⟩ := law hk safe W wpos
  let C := max J N
  have hC : 1 ≤ C := hJ.trans (le_max_left ..)
  refine ⟨C,hC,?_⟩
  intro t θ x q ht hc hθ hθ1 hx p r v i o hv hq hr hi ho he hw ha other near
  have t1 : t ≤ 1 := hc.trans ((div_le_iff₀ (by linarith : 0<C)).mpr (by simpa using hC))
  have tj := hc.trans (one_div_le_one_div_of_le (zero_lt_one.trans_le hJ) (le_max_left J N))
  have tn := hc.trans (one_div_le_one_div_of_le (zero_lt_one.trans_le hN) (le_max_right J N))
  let E := t^3+t^2*θ
  have e0 : 0≤E := by dsimp [E]; positivity
  have low : t^3 ≤ E := le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) hθ)
  have high : E ≤ 2*t^2 := by
    dsimp [E]; nlinarith only [mul_le_mul_of_nonneg_left t1 (sq_nonneg t),mul_le_mul_of_nonneg_left hθ1 (sq_nonneg t)]
  have ideal := measured_le (comp t x ht tj hx)
  have cmp := (measured_dom o (normalize t v r)).trans ((lip t ⟨ht,t1⟩ v hv r hr q hq).trans (mul_le_mul_of_nonneg_left near L.coe_nonneg))
  have obs : ‖measured o-measured (endpoint t i)‖ ≤ B*E := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (measured (normalize t v r)) _).trans
    apply (add_le_add cmp ideal).trans
    dsimp only [B]; nlinarith only [mul_le_mul_of_nonneg_left low (zero_le_one.trans hJ)]
  have o2 := obs.trans (mul_le_mul_of_nonneg_left high bpos)
  have slowMove := slow_bound (mul_nonneg (by norm_num : (0:ℝ)≤2) bpos) hM (p:=i) (q:=o) hw ha
    (by convert o2 using 1; ring) (by
      intro j h1 h2 h3 h4
      cases j <;> first | contradiction | exact other _ h1 h2 h3 h4)
  have h := rate t θ i o ht tn hθ hi ho he
    (obs.trans (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith : B≤W) e0)) slowMove
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) e0)

#print axioms raw_pair
end EoS.R5.ConeMetric.Coordinates

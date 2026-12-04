module
public import EoS.R5ConePairAction

/-! Transfer the corrected area from a quadratic pair endpoint to an arbitrary
nearby measured endpoint. Its even slow coefficients can move quadratically,
while the measured phase can have a summable stable entry error. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeAction.Pair
open R3.Action R4.Action Set
open scoped ContDiff

def measured (p : State) := (p .slope, phase p)
def slow (p : State) : State := fun i => match i with
  | .logAmp | .momentum => 0
  | i => p i

def corrected (G : CircleState → ℝ) (t : ℝ) (p : State) :=
  p .slope * phaseArea (phase p) + t*chi G p (phase p)

private theorem compact_lip {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hk : IsCompact K) {f : X → ℝ} (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    ∃ L, LipschitzOnWith L f K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  intro x hx
  obtain ⟨L,V,mem,lip⟩ := ((hf x hx).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  exact ⟨L,V,mem_nhdsWithin_of_mem_nhds mem,lip⟩

/-- The measured slope, confinement, log amplitude and momentum need only
match the explicit pair formula up to δ³+δ²θ. All other slow coefficients in
the corrector can change by O(δ²). No smoothness of the perturbation is used. -/
theorem perturbed_pair : ∃ G : CircleState → ℝ, Taylor.Smooth G ∧ ∀ {K : Set State},
    IsCompact K → (∀ p ∈ K, 0 < p .slope ∧ 0 < p .confinement) →
    ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 1 ≤ C ∧ ∀ t θ p q, 0 ≤ t → t ≤ 1/C → 0 ≤ θ →
      p ∈ K → q ∈ K → endpoint t p ∈ K →
      ‖measured q - measured (endpoint t p)‖ ≤ M*(t^3+t^2*θ) →
      ‖slow q-slow p‖ ≤ M*t^2 →
      |corrected G t q - Real.exp (2*drift p*t^2)*corrected G t p| ≤ C*(t^3+t^2*θ) := by
  obtain ⟨G,sG,model⟩ := quadratic_pair
  refine ⟨G,sG,?_⟩
  intro K hk pos M hM
  obtain ⟨B,hB,law⟩ := model hk pos
  let A (p : ℝ × CircleState) := p.1*phaseArea p.2
  let H (p : State × CircleState) := chi G p.1 p.2
  have contP : Continuous phase := by unfold phase; fun_prop
  have contM : Continuous measured := (continuous_apply _).prodMk contP
  have contS : Continuous slow := by
    apply continuous_pi
    intro i
    cases i <;> first | exact continuous_const | exact continuous_apply _
  obtain ⟨L,lip⟩ := compact_lip (hk.image contM) (f:=A) (by
    rintro _ ⟨p,hp,rfl⟩
    have sm := (physical_differentials.1.contDiffAt (cylinder_open.mem_nhds (show phase p ∈ positiveCylinder from (pos p hp).2))).comp (measured p) contDiffAt_snd
    exact contDiffAt_fst.mul sm)
  let U : Set (State × CircleState) := Prod.snd ⁻¹' positiveCylinder
  have op : IsOpen U := cylinder_open.preimage continuous_snd
  have sH : ContDiffOn ℝ ∞ H U := chi_smooth sG contDiffOn_fst contDiffOn_snd (fun _ hx => hx)
  obtain ⟨J,lipJ⟩ := compact_lip ((hk.image contS).prod (hk.image contP)) (f:=H) (by
    rintro x ⟨_,p,hp,h⟩
    have inU : x ∈ U := by change x.2 ∈ positiveCylinder; rw [← h]; exact (pos p hp).2
    exact sH.contDiffAt (op.mem_nhds inU))
  let C := B+L*M+2*J*M
  have bl : B ≤ C := by dsimp [C]; nlinarith [mul_nonneg L.coe_nonneg hM,mul_nonneg J.coe_nonneg hM]
  have hC : 1 ≤ C := hB.trans bl
  refine ⟨C,hC,?_⟩
  intro t θ p q ht htC hθ hp hq he hm hc
  let r := endpoint t p
  let e := t^3+t^2*θ
  have e0 : 0 ≤ e := by dsimp [e]; positivity
  have t1 : t ≤ 1 := htC.trans ((div_le_iff₀ (by linarith : 0<C)).mpr (by simpa using hC))
  have tl : t ≤ 1/B := htC.trans (one_div_le_one_div_of_le (by linarith) bl)
  have base := (law t p ht tl hp).2
  have aa := lip.norm_sub_le (mem_image_of_mem measured hq) (mem_image_of_mem measured he)
  rw [Real.norm_eq_abs] at aa
  have ae : |A (measured q)-A (measured r)| ≤ L*(M*e) := aa.trans (mul_le_mul_of_nonneg_left hm L.coe_nonneg)
  have cc := lipJ.norm_sub_le (x:=(slow q,phase q)) (y:=(slow p,phase r))
    ⟨mem_image_of_mem slow hq,mem_image_of_mem phase hq⟩
    ⟨mem_image_of_mem slow hp,mem_image_of_mem phase he⟩
  have ph : ‖phase q-phase r‖ ≤ M*e := (le_max_right _ _).trans hm
  have prod : ‖(slow q,phase q)-(slow p,phase r)‖ ≤ M*t^2+M*e := by
    change max ‖slow q-slow p‖ ‖phase q-phase r‖ ≤ _
    exact max_le (hc.trans (le_add_of_nonneg_right (mul_nonneg hM e0)))
      (ph.trans (le_add_of_nonneg_left (mul_nonneg hM (sq_nonneg t))))
  have ce : |chi G q (phase q)-chi G p (phase r)| ≤ J*(M*t^2+M*e) :=
    cc.trans (mul_le_mul_of_nonneg_left prod J.coe_nonneg)
  have balance : corrected G t q - Real.exp (2*drift p*t^2)*corrected G t p =
      (A (measured q)-A (measured r))+t*(chi G q (phase q)-chi G p (phase r))+defect G t p := by
    dsimp only [corrected,A,measured,defect,r]; ring
  rw [balance]
  apply (abs_add_le ..).trans
  have weighted : |t*(chi G q (phase q)-chi G p (phase r))| ≤ t*(J*(M*t^2+M*e)) := by
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left ce ht
  apply (add_le_add ((abs_add_le ..).trans (add_le_add ae weighted)) base).trans
  have je : 0 ≤ (J:ℝ)*M := mul_nonneg J.coe_nonneg hM
  have t3 : t^3 ≤ e := le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) hθ)
  have te : t*e ≤ e := mul_le_of_le_one_left e0 t1
  dsimp only [C]
  change _ ≤ (B+L*M+2*J*M)*e
  nlinarith only [mul_le_mul_of_nonneg_left t3 (by linarith : 0 ≤ B),
    mul_le_mul_of_nonneg_left t3 je,mul_le_mul_of_nonneg_left te je]

#print axioms perturbed_pair
end EoS.R5.ConeAction.Pair

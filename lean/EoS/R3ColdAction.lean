module

public import EoS.R3ColdActionStatement
public import EoS.R3Action
public import EoS.R3Geometry
public import EoS.ClassAAction

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open MeasureTheory Filter
open scoped Topology

private def mom (b H v : ℝ) := Real.sqrt (2*(H - V b 1 v))

private theorem extent (b H : ℝ) (hb : 0 < b) :
    let a := center b 1
    let R := radius (H/b+a)
    ∀ x, x ∉ Set.Ioc (a-R) (a+R) → mom b H x = 0 := by
  intro a R x hx
  have far : R ≤ |x-a| := by
    rcases le_or_gt x (a-R) with h | h
    · exact le_trans (by linarith : R ≤ -(x-a)) (neg_le_abs _)
    · have h' : a+R < x := lt_of_not_ge (fun h' => hx ⟨h,h'⟩)
      exact le_trans (by linarith : R ≤ x-a) (le_abs_self _)
  have shape := (scaling b 1 hb (by norm_num)).1 (x-a)
  change V b 1 (x-a+a) = b*(W (x-a)-a) at shape
  rw [sub_add_cancel] at shape
  have hz := (scaling b 1 hb (by norm_num)).2.1 (H/b+a) (x-a) far
  unfold mom
  rw [shape, show 2*(H-b*(W (x-a)-a)) = b*(2*((H/b+a)-W (x-a))) by
    field_simp; ring, Real.sqrt_mul hb.le, hz, mul_zero]

private theorem full_area (b H : ℝ) (hb : 0 < b) :
    area b 1 H = (∫ x, mom b H x)/Real.pi ∧ Integrable (mom b H) := by
  let a := center b 1
  let R := radius (H/b+a)
  have zero := extent b H hb
  have hR : 0 ≤ R := by dsimp [R,radius]; positivity
  have hc : Continuous (mom b H) := by unfold mom V; fun_prop
  constructor
  · change (∫ x in (a-R)..(a+R), mom b H x)/Real.pi = _
    rw [intervalIntegral.integral_of_le (by linarith : a-R ≤ a+R),
        setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  · apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a-R) (b := a+R))
    intro x h
    by_contra hn
    exact h (zero x (fun hx => hn ⟨hx.1.le, hx.2⟩))

private theorem seed_area (E : ℝ) (hE : 1 ≤ E) :
    area 1 1 (V 1 1 (-E)) = EoS.ClassA.seedAction E := by
  rw [(full_area 1 _ (by norm_num)).1]
  unfold EoS.ClassA.seedAction
  rw [intervalIntegral.integral_of_le (by linarith : -(2*(E+1)) ≤ 4*(E+1))]
  have eq : mom 1 (V 1 1 (-E)) = EoS.ClassA.seedMomentum E := by
    funext x
    simp [mom, V, EoS.ClassA.seedMomentum, EoS.ClassA.frozenV]
  rw [eq, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  apply (EoS.ClassA.entry_action E hE).1 x
  by_cases h : x ≤ -(2*(E+1))
  · exact Or.inl h
  · exact Or.inr (le_of_not_gt (fun h' => hx ⟨lt_of_not_ge h,h'.le⟩))

private theorem left_mom_zero (E x : ℝ) (hE : 1 ≤ E) (hx : x ≤ -E) :
    mom 1 (V 1 1 (-E)) x = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  have hq : Real.exp (2*(-E)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have expdiff := Real.add_one_le_exp (2*x+2*E)
  have prod := mul_le_mul_of_nonneg_left expdiff (Real.exp_pos (2*(-E))).le
  rw [← Real.exp_add, show 2*(-E)+(2*x+2*E) = 2*x by ring] at prod
  have bound := mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ -(2*x+2*E))
  unfold V
  nlinarith only [prod, bound, hx]

private theorem one_step_area (ε E p : ℝ) (he : 0 < ε) (hE : 1 ≤ E) :
    Real.sqrt (1+ε) * area 1 1 (V 1 1 (-E)) ≤
      area (1+ε) 1 (p^2/2 + V (1+ε) 1 (-E)) := by
  let b := 1+ε
  let H := p^2/2 + V b 1 (-E)
  have hb : 0 < b := by dsimp [b]; positivity
  have h0 := full_area 1 (V 1 1 (-E)) (by norm_num)
  have h1 := full_area b H hb
  have cmp (x : ℝ) : Real.sqrt b * mom 1 (V 1 1 (-E)) x ≤ mom b H x := by
    by_cases h : x ≤ -E
    · rw [left_mom_zero E x hE h, mul_zero]
      exact Real.sqrt_nonneg _
    · unfold mom
      rw [← Real.sqrt_mul hb.le]
      apply Real.sqrt_le_sqrt
      have expbound : Real.exp (2*(-E)) ≤ Real.exp (2*x) :=
        Real.exp_le_exp.mpr (by linarith)
      have := mul_nonneg he.le (sub_nonneg.mpr expbound)
      dsimp [H,V,b]
      nlinarith [sq_nonneg p]
  change Real.sqrt b * _ ≤ area b 1 H
  rw [h0.1, h1.1, ← mul_div_assoc, ← integral_const_mul]
  exact div_le_div_of_nonneg_right (integral_mono (h0.2.const_mul _) h1.2 cmp) Real.pi_pos.le

theorem cold_step : ColdStepStatement := by
  intro ε E he hs hE A x
  have sx : 0 < x := mul_pos (Real.sqrt_pos.mpr he) (Real.exp_pos _)
  have logx : Real.log (x/Real.sqrt ε) = -E := by
    dsimp [x]
    rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr he).ne',Real.log_exp]
  have first : orbit A ε x 1 = ⟨-x,ε-x^2/2,ε⟩ := by
    rw [sliding_orbit,Sliding.orbit,Sliding.orbit,Sliding.step_eq]
    dsimp
    congr 1 <;> ring
  have zero : orbit A ε x 0 = ⟨x,0,0⟩ := rfl
  rw [first,zero]
  simp only [stateArea, A, add_zero, one_mul, mul_zero, zero_div, sq, abs_neg,
    abs_of_pos sx, logx, zero_add]
  let I := area 1 1 (V 1 1 (-E))
  have lb : E*Real.sqrt E/(4*Real.pi) ≤ I := by
    rw [show I = EoS.ClassA.seedAction E by exact seed_area E hE]
    exact (EoS.ClassA.entry_action E hE).2.1
  have comp := one_step_area ε E ((ε-x^2/2)/Real.sqrt ε) he hE
  have ht := Real.sq_sqrt (by linarith : 0 ≤ 1+ε)
  have h2 : Real.sqrt (1+ε) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have h1 : 1 ≤ Real.sqrt (1+ε) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hg : ε/3 ≤ Real.sqrt (1+ε) - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have nonneg : 0 ≤ E*Real.sqrt E/(4*Real.pi) := by positivity
  have prod := mul_le_mul hg lb nonneg (sub_nonneg.mpr h1)
  have goal : ε*E*Real.sqrt E/(12*Real.pi) + I ≤
      area (1+ε) 1 (((ε-x^2/2)/Real.sqrt ε)^2/2+V (1+ε) 1 (-E)) := by
    change Real.sqrt (1+ε) * I ≤ _ at comp
    nlinarith [show ε/3 * (E*Real.sqrt E/(4*Real.pi)) = ε*E*Real.sqrt E/(12*Real.pi) by ring]
  exact (le_sub_iff_add_le).2 (by simpa [I,sq] using goal)

theorem cold_sequence : ColdSequenceStatement := by
  unfold ColdSequenceStatement
  intro ε E A
  constructor
  · have hk := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hlim := (hk.pow 3).add hk
    simpa only [zero_pow (by decide : 3 ≠ 0), zero_add] using
      hlim.congr (fun n => by dsimp [ε,E]; field_simp)
  · intro n x
    have h : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hp : 0 < ε n := by dsimp [ε]; positivity
    have hs : ε n ≤ 1 := by
      dsimp [ε]
      apply (div_le_one (by positivity)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg ((n:ℝ)+1)), sq_nonneg (n:ℝ)]
    have hE : 1 ≤ E n := by dsimp [E]; nlinarith [sq_nonneg (n:ℝ)]
    have q := cold_step (ε n) (E n) hp hs hE
    have eq : ε n*E n*Real.sqrt (E n)/(12*Real.pi) = 1/(12*Real.pi) := by
      dsimp [ε,E]
      rw [Real.sqrt_sq (by positivity)]
      field_simp
    exact eq ▸ q

example : type_of% cold_step = ColdStepStatement := rfl
example : type_of% cold_sequence = ColdSequenceStatement := rfl
#print axioms cold_step
#print axioms cold_sequence

end EoS.R3.Action

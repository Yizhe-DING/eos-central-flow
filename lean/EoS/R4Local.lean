module

public import EoS.R4Projection

@[expose] public section
noncomputable section
namespace EoS.R4
open Set Filter
open scoped ContDiff Topology

private abbrev Arg := ℝ × Phase
private def S (D : Data) (w : Arg) := scaledStep D w.1 w.2
private def P (D : Data) (w : Arg) := pairStep D w.1 w.2
private def G (D : Data) := {w : Arg | w.2∈omega D ∧ S D w∈omega D ∧ P D w∈omega D}

theorem pair_smooth (D : Data) : ContDiff ℝ ∞ (fun w : ℝ × Phase => pairStep D w.1 w.2) :=
  (scaled_smooth D).comp (contDiff_fst.prodMk (scaled_smooth D))

private theorem domain_open (D : Data) : IsOpen (G D) :=
  ((omega_open D).preimage continuous_snd).inter
    (((omega_open D).preimage (scaled_smooth D).continuous).inter
      ((omega_open D).preimage (pair_smooth D).continuous))

private theorem domain_zero (D : Data) {p : Phase} (hp : p∈omega D) : (0,p)∈G D := by
  refine ⟨hp,?_,?_⟩
  · rw [S,scaled_zero]; exact ⟨hp.1,neg_ne_zero.mpr hp.2⟩
  · simpa only [P,pair_zero] using hp

def corrected (D : Data) (U : Phase → ℝ) (t : ℝ) (p : Phase) :=
  ((frozen D p+t*U p)+(frozen D (scaledStep D t p)+t*U (scaledStep D t p)))/2

private def defect (D : Data) (U : Phase → ℝ) (w : Arg) :=
  frozen D (P D w)+w.1*U (P D w)-(frozen D w.2+w.1*U w.2)-
    2*w.1^2*kappa D w.2.1*frozen D w.2

private def zError (D : Data) (w : Arg) :=
  let t := w.1
  let p := w.2
  let x := p.2.1
  let y := (t*p.2.2,p.1)
  (-(pz D.h y + pz D.s y*x^2/2+t*pz D.φ y*x^3+t^2*pz D.ψ y*x^4+
    t^3*(fderiv ℝ D.B (t*x,y) (0,0,1))*x^5))-speed D p.1

private theorem zError_smooth (D : Data) : ContDiff ℝ ∞ (zError D) := by
  have H := pz_smooth D.smoothH; have F := pz_smooth D.smoothPhi
  have S' := pz_smooth D.smoothS; have D' := pz_smooth D.smoothPsi
  have B := D.smoothB.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  unfold zError; dsimp only; fun_prop

private theorem zError_zero (D : Data) (p : Phase) : zError D (0,p)=0 := by
  simp [zError,s_pz_zero,speed_pz]

private theorem zError_identity (D : Data) (t : ℝ) (p : Phase) :
    (scaledStep D t p).1-p.1-t^2*speed D p.1 = t^2*zError D (t,p) := by
  unfold zError scaledStep; dsimp only; ring

private theorem corr_zero (D : Data) (U : Phase → ℝ) (p : Phase) : corrected D U 0 p=frozen D p := by
  simp [corrected,scaled_zero,frozen,Real.log_neg_eq_log]

private theorem jet_flat {g : Arg → ℝ} {D : Data} (hg : ContDiffOn ℝ ∞ g (G D))
    {p : Phase} (hp : p∈omega D) (jet : Action.Jet2 (fun t => g (t,p)) 0 0 0) :
    ∀ j < 3, Action.timeJet j g (0,p)=0 := by
  have op := domain_open D
  have mem := domain_zero D hp
  intro j hj; interval_cases j
  · exact jet.val0
  · exact (Action.timeJet_deriv op hg 0 0 p mem).unique jet.first
  · have near : (fun t => Action.timeJet 1 g (t,p)) =ᶠ[𝓝 0] deriv (fun t => g (t,p)) := by
      have openT : IsOpen {t : ℝ | (t,p) ∈ G D} := op.preimage (continuous_id.prodMk continuous_const)
      filter_upwards [openT.mem_nhds mem] with t ht using (Action.timeJet_deriv op hg 0 t p ht).deriv.symm
    exact ((Action.timeJet_deriv op hg 1 0 p mem).congr_of_eventuallyEq near.symm).unique jet.second

/-- On each fixed compact phase set the corrected observable is an Euler
step for the slow field, to cubic order in the square-root step size. -/
theorem compact_slow_step_smooth (jet : PairActionJet) (D : Data) :
    ∃ U : Phase → ℝ, ContDiffOn ℝ ∞ U (omega D) ∧ ∀ K : Set Phase, IsCompact K → K ⊆ omega D →
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t p, 0<t → t≤1/L → p∈K →
      let q := scaledStep D t p
      let F : Plane := (p.1,corrected D U t p)
      let H : Plane := (q.1,corrected D U t q)
      q∈omega D ∧
      |measured D t p-F.2|+|t*p.2.2| ≤ L*t ∧
      |measured D t q-H.2|+|t*q.2.2| ≤ L*t ∧
      ‖H-F-t^2 • rhs D F‖ ≤ L*t^3 := by
  obtain ⟨U,hu,law⟩ := jet D
  refine ⟨U,hu,?_⟩
  intro K hc sub
  let V := G D
  let s := S D
  let p₂ := P D
  have h₀ : MapsTo Prod.snd V (omega D) := fun _ h => h.1
  have h₁ : MapsTo s V (omega D) := fun _ h => h.2.1
  have h₂ : MapsTo p₂ V (omega D) := fun _ h => h.2.2
  have one : ContDiffOn ℝ ∞ s V := (scaled_smooth D).contDiffOn
  have two : ContDiffOn ℝ ∞ p₂ V := (pair_smooth D).contDiffOn
  let v (f : Arg → Phase) (w : Arg) := frozen D (f w)+w.1*U (f w)
  have vs {f : Arg → Phase} (sm : ContDiffOn ℝ ∞ f V) (map : MapsTo f V (omega D)) :
      ContDiffOn ℝ ∞ (v f) V :=
    ((frozen_smooth D).comp sm map).add (contDiffOn_fst.mul (hu.comp sm map))
  have vm {f : Arg → Phase} (sm : ContDiffOn ℝ ∞ f V) (map : MapsTo f V (omega D)) :
      ContDiffOn ℝ ∞ (fun w => measured D w.1 (f w)) V :=
    (measured_smooth D).comp (contDiffOn_fst.prodMk sm) map
  let j (w : Arg) := corrected D U w.1 w.2
  let j' (w : Arg) := corrected D U w.1 (s w)
  have sj : ContDiffOn ℝ ∞ j V := ((vs contDiffOn_snd h₀).add (vs one h₁)).div_const 2
  have sj' : ContDiffOn ℝ ∞ j' V := ((vs one h₁).add (vs two h₂)).div_const 2
  let g : Fin 6 → Arg → ℝ := ![
    (fun w => measured D w.1 w.2-j w), (fun w => w.1*w.2.2.2),
    (fun w => measured D w.1 (s w)-j' w), (fun w => w.1*(s w).2.2),
    zError D, (fun w => kappa D w.2.1*(j w-frozen D w.2))]
  have sk := (kappa_smooth D).contDiffOn.comp (contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _))
      (s:=V) (mapsTo_univ _ _)
  have smooth (i : Fin 6) : ContDiffOn ℝ ∞ (g i) V := by
    fin_cases i
    · exact (vm contDiffOn_snd h₀).sub sj
    · exact contDiffOn_fst.mul contDiffOn_snd.snd.snd
    · exact (vm one h₁).sub sj'
    · exact contDiffOn_fst.mul one.snd.snd
    · exact (zError_smooth D).contDiffOn
    · exact sk.mul (sj.sub ((frozen_smooth D).comp contDiffOn_snd h₀))
  have zeros (i : Fin 6) (p : Phase) : g i (0,p)=0 := by
    fin_cases i <;> simp [g,j,j',corr_zero,measured_zero,zError_zero]
  have df : ContDiffOn ℝ ∞ (defect D U) V :=
    ((vs two h₂).sub (vs contDiffOn_snd h₀)).sub
      (((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul sk).mul ((frozen_smooth D).comp contDiffOn_snd h₀))
  have op := domain_open D
  have inside (p : Phase) (hp : p∈K) := domain_zero D (sub hp)
  have linear (i : Fin 6) := Action.compact_flat op hc inside (smooth i) 1 (by
    intro p hp j hj
    obtain rfl : j=0 := by omega
    exact zeros i p)
  choose A aPos linearB using linear
  obtain ⟨B,hB,cubic⟩ := Action.compact_flat op hc inside df 3
    (fun p hp => jet_flat df (sub hp) (law p (sub hp)))
  let C := B+∑ i, A i
  have sa (i : Fin 6) : A i ≤ ∑ j, A j := Finset.single_le_sum (f:=A)
    (fun j _ => (zero_le_one.trans (aPos j))) (Finset.mem_univ _)
  have aC (i : Fin 6) : A i ≤ C := by dsimp [C]; linarith [sa i]
  have bC : B ≤ C := by dsimp [C]; linarith [sa 0,aPos 0]
  have c1 : 1 ≤ C := hB.trans bC
  refine ⟨2*C,by linarith,?_⟩
  intro t p ht ht' hp
  have small {a : ℝ} (ha : 1≤a) (ac : a≤C) : t≤1/a :=
    ht'.trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  have test (i : Fin 6) : |g i (t,p)| ≤ C*t := by
    have := (linearB i t p ht.le (small (aPos i) (aC i)) hp).2
    simpa only [pow_one] using this.trans (mul_le_mul_of_nonneg_right (aC i) (by positivity))
  obtain ⟨hDom,cub⟩ := cubic t p ht.le (small hB bC) hp
  have b3 := cub.trans (mul_le_mul_of_nonneg_right bC (by positivity))
  dsimp only
  refine ⟨hDom.2.1,?_,?_,?_⟩
  · linarith only [show |measured D t p-corrected D U t p|≤C*t from test 0,
      show |t*p.2.2|≤C*t from test 1]
  · linarith only [show |measured D t (scaledStep D t p)-corrected D U t (scaledStep D t p)|≤C*t from test 2,
      show |t*(scaledStep D t p).2.2|≤C*t from test 3]
  rw [Prod.norm_def,max_le_iff]
  constructor
  · change |(scaledStep D t p).1-p.1-t^2*speed D p.1| ≤ _
    rw [zError_identity,abs_mul,abs_of_nonneg (sq_nonneg t)]
    have h := mul_le_mul_of_nonneg_left (show |zError D (t,p)| ≤ C*t from test 4) (sq_nonneg t)
    nlinarith only [h, mul_nonneg (show 0≤C by linarith) (pow_nonneg ht.le 3)]
  · change |corrected D U t (scaledStep D t p)-corrected D U t p-
        t^2*(kappa D p.1*corrected D U t p)| ≤ _
    have eqn : corrected D U t (scaledStep D t p)-corrected D U t p-
        t^2*(kappa D p.1*corrected D U t p) = (1/2:ℝ)*defect D U (t,p)-t^2*g 5 (t,p) := by
      dsimp [defect,corrected,g,j,P,pairStep]; ring
    rw [eqn]
    have tri := norm_sub_le ((1/2:ℝ)*defect D U (t,p)) (t^2*g 5 (t,p))
    simp only [Real.norm_eq_abs] at tri
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t),abs_of_pos (by norm_num : (0:ℝ)<1/2)] at tri
    nlinarith only [tri,b3,mul_le_mul_of_nonneg_left (test 5) (sq_nonneg t),
      mul_nonneg (show 0≤C by linarith) (pow_nonneg ht.le 3)]

theorem compact_slow_step (jet : PairActionJet) (D : Data) :
    ∃ U : Phase → ℝ, ∀ K : Set Phase, IsCompact K → K ⊆ omega D →
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t p, 0<t → t≤1/L → p∈K →
      let q := scaledStep D t p
      let F : Plane := (p.1,corrected D U t p)
      let H : Plane := (q.1,corrected D U t q)
      q∈omega D ∧
      |measured D t p-F.2|+|t*p.2.2| ≤ L*t ∧
      |measured D t q-H.2|+|t*q.2.2| ≤ L*t ∧
      ‖H-F-t^2 • rhs D F‖ ≤ L*t^3 := by
  obtain ⟨U,_,proof⟩ := compact_slow_step_smooth jet D
  exact ⟨U,proof⟩

end EoS.R4

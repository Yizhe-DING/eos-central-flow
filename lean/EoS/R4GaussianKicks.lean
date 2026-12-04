module

public import EoS.R4Drift

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss
open Set Filter Topology
open scoped ContDiff

def tilt (D : Data) (t : ℝ) (p : Phase) (v : ℝ) : Phase :=
  let q := scaledStep D t p
  (q.1,q.2.1+v,q.2.2)

private theorem tilt0 (D : Data) (t : ℝ) (p : Phase) : tilt D t p 0=scaledStep D t p := by
  simp [tilt]

private abbrev Par := ℝ × Phase
private abbrev Inp := ℝ × Par
private def kicked (D : Data) (sg : ℝ) (w : Inp) := tilt D w.2.1 w.2.2 (sg*w.1)
private def dom (D : Data) (w : Inp) (sg : ℝ) :=
  kicked D sg w∈omega D ∧ scaledStep D w.2.1 (kicked D sg w)∈omega D
private def domain (D : Data) := {w : Inp | dom D w 0 ∧ dom D w 1 ∧ dom D w (-1)}

private theorem tiltSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Data) {t v : E→ℝ} {p : E→Phase} (st : ContDiff ℝ ∞ t)
    (sp : ContDiff ℝ ∞ p) (sv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun w => tilt D (t w) (p w) (v w)) := by
  have sm := (scaled_smooth D).comp (st.prodMk sp)
  exact sm.fst.prodMk ((sm.snd.fst.add sv).prodMk sm.snd.snd)

private theorem kickSmooth (D : Data) (sg : ℝ) : ContDiff ℝ ∞ (kicked D sg) :=
  tiltSmooth D contDiff_snd.fst contDiff_snd.snd (contDiff_const.mul contDiff_fst)

private theorem openDom (D : Data) : IsOpen (domain D) := by
  have op (sg : ℝ) : IsOpen {w : Inp | dom D w sg} :=
    ((omega_open D).preimage (kickSmooth D sg).continuous).inter
      ((omega_open D).preimage ((scaled_smooth D).comp (contDiff_snd.fst.prodMk (kickSmooth D sg))).continuous)
  exact (op 0).inter ((op 1).inter (op (-1)))

private theorem atOrigin (D : Data) (p : Phase) (hp : p∈omega D) : (0,0,p)∈domain D := by
  have safe (a : ℝ) : dom D (0,0,p) a := by
    simpa [dom,kicked,tilt,scaled_zero,omega] using
      (show (0<beta D p.1 ∧ p.2.1≠0) ∧ (0<beta D p.1 ∧ p.2.1≠0) from ⟨hp,hp⟩)
  exact ⟨safe 0,safe 1,safe (-1)⟩

private def actionAt (D : Data) (U : Phase→ℝ) (sg : ℝ) (w : Inp) :=
  corrected D U w.2.1 (kicked D sg w)

private theorem actionSmooth (D : Data) {U : Phase→ℝ} (hu : ContDiffOn ℝ ∞ U (omega D))
    (s : SignType) : ContDiffOn ℝ ∞ (actionAt D U (s:ℝ)) (domain D) := by
  have safe : ∀ w∈domain D, dom D w (s:ℝ) := by
    intro w hw; cases s with
    | zero => exact hw.1
    | pos => exact hw.2.1
    | neg => exact hw.2.2
  have c := kickSmooth D (s:ℝ)
  have f := (scaled_smooth D).comp (contDiff_snd.fst.prodMk c)
  have obs {g : Inp→Phase} (sm : ContDiff ℝ ∞ g) (ht : MapsTo g (domain D) (omega D)) :
      ContDiffOn ℝ ∞ (fun w => frozen D (g w)+w.2.1*U (g w)) (domain D) :=
    ((frozen_smooth D).comp sm.contDiffOn ht).add (contDiffOn_snd.fst.mul (hu.comp sm.contDiffOn ht))
  exact ((obs c (fun w hw => (safe w hw).1)).add (obs f (fun w hw => (safe w hw).2))).div_const 2

/-- Uniform in the time step, the absolute scaled kick ranges over a fixed interval.
All three successor phases remain on an ordinary compact set of safe amplitudes. -/
theorem kickBounds (D : Data) {U : Phase→ℝ} (hu : ContDiffOn ℝ ∞ U (omega D))
    {K : Set Phase} (hk : IsCompact K) (sub : K⊆omega D) :
    ∃ B : ℝ, 1≤B ∧ ∃ K' : Set Phase, IsCompact K' ∧ K'⊆omega D ∧
    ∀ t p v, 0≤t → t≤1/B → p∈K → |v|≤1/B →
      tilt D t p v∈K' ∧
      |corrected D U t (tilt D t p v)-corrected D U t (scaledStep D t p)|≤B*|v| ∧
      |(corrected D U t (tilt D t p v)-corrected D U t (scaledStep D t p))+
        (corrected D U t (tilt D t p (-v))-corrected D U t (scaledStep D t p))|≤B*v^2 := by
  let V := domain D
  let Z := {w : Par | (0,w)∈V}
  have oz : IsOpen Z := (openDom D).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨A,hA,zA⟩ := Action.compact_flat oz hk (fun p hp => atOrigin D p (sub hp))
    (g:=fun _ => (0:ℝ)) contDiffOn_const 0 (by omega)
  let H : Set Par := Icc 0 (1/A) ×ˢ K
  have hc : IsCompact H := isCompact_Icc.prod hk
  have ins (w : Par) (hw : w∈H) : (0,w)∈V := (zA w.1 w.2 hw.1.1 hw.1.2 hw.2).1
  let df (s : SignType) (w : Inp) := actionAt D U (s:ℝ) w-actionAt D U 0 w
  have ds (s : SignType) : ContDiffOn ℝ ∞ (df s) V := (actionSmooth D hu s).sub (actionSmooth D hu 0)
  have base (s : SignType) (w : Par) : df s (0,w)=0 := by simp [df,actionAt,kicked]
  have first (s : SignType) := Action.compact_flat (openDom D) hc ins (ds s) 1 (by
    intro w _ j hj; obtain rfl : j=0 := by omega
    exact base s w)
  let both (w : Inp) := df 1 w+df (-1) w
  have sm : ContDiffOn ℝ ∞ both V := (ds 1).add (ds (-1))
  have symm (u : ℝ) (w : Par) : both (-u,w)=both (u,w) := by simp [both,df,actionAt,kicked,add_comm]
  obtain ⟨L,hL,estimate⟩ := Action.compact_flat (openDom D) hc ins sm 2 (by
    intro w hw j hj; interval_cases j
    · change df 1 (0,w)+df (-1) (0,w)=0; rw [base,base,add_zero]
    · have h := Action.timeJet_deriv (openDom D) sm 0 0 w (ins w hw)
      have neg := h.comp_of_eq (0:ℝ) (hasDerivAt_neg (0:ℝ)) (by simp)
      change HasDerivAt (fun t => both (-t,w)) (_ * -1) 0 at neg
      rw [funext (fun t => symm t w)] at neg
      linarith only [h.unique neg])
  obtain ⟨F,hF,pos⟩ := first 1
  obtain ⟨G,hG,neg⟩ := first (-1)
  let B := max (max A L) (max F G)
  have ab : A≤B := (le_max_left _ _).trans (le_max_left _ _)
  have lb : L≤B := (le_max_right _ _).trans (le_max_left _ _)
  have fb : F≤B := (le_max_left _ _).trans (le_max_right _ _)
  have gb : G≤B := (le_max_right _ _).trans (le_max_right _ _)
  have b1 := hA.trans ab
  have limit {x : ℝ} (hx : 1≤x) (bx : x≤B) : 1/B≤1/x := one_div_le_one_div_of_le (by linarith) bx
  let window : Set Inp := Icc 0 (1/B) ×ˢ H
  let box := kicked D 1 '' window ∪ kicked D (-1) '' window
  have imageSafe (s : ℝ) (who : s=1 ∨ s= -1) : kicked D s '' window ⊆ omega D := by
    rintro _ ⟨⟨v,w⟩,⟨hv,hw⟩,rfl⟩
    have mem := (estimate v w hv.1 (hv.2.trans (limit hL lb)) hw).1
    rcases who with rfl | rfl
    · exact mem.2.1.1
    · exact mem.2.2.1
  refine ⟨B,b1,box,((isCompact_Icc.prod hc).image (kickSmooth D 1).continuous).union
    ((isCompact_Icc.prod hc).image (kickSmooth D (-1)).continuous),
    union_subset (imageSafe 1 (Or.inl rfl)) (imageSafe (-1) (Or.inr rfl)),?_⟩
  intro t p v ht htB hp hv
  have th : (t,p)∈H := ⟨⟨ht,htB.trans (limit hA ab)⟩,hp⟩
  have vh : (|v|,t,p)∈window := ⟨⟨abs_nonneg _,hv⟩,th⟩
  have f := (pos |v| (t,p) (abs_nonneg _) (hv.trans (limit hF fb)) th).2
  have g := (neg |v| (t,p) (abs_nonneg _) (hv.trans (limit hG gb)) th).2
  have a := (estimate |v| (t,p) (abs_nonneg _) (hv.trans (limit hL lb)) th).2
  have ff := f.trans (mul_le_mul_of_nonneg_right fb (pow_nonneg (abs_nonneg v) 1))
  have gg := g.trans (mul_le_mul_of_nonneg_right gb (pow_nonneg (abs_nonneg v) 1))
  have aa := a.trans (mul_le_mul_of_nonneg_right lb (sq_nonneg |v|))
  rcases le_total 0 v with hv'|hv'
  · refine ⟨Or.inl ⟨(|v|,t,p),vh,by simp [kicked,abs_of_nonneg hv']⟩,?_,?_⟩
    · simpa [df,actionAt,kicked,tilt0,abs_of_nonneg hv'] using ff
    · simpa [both,df,actionAt,kicked,tilt0,abs_of_nonneg hv'] using aa
  · refine ⟨Or.inr ⟨(|v|,t,p),vh,by simp [kicked,abs_of_nonpos hv']⟩,?_,?_⟩
    · simpa [df,actionAt,kicked,tilt0,abs_of_nonpos hv'] using gg
    · simpa [both,df,actionAt,kicked,tilt0,abs_of_nonpos hv',add_comm] using aa

end EoS.R4.Gauss

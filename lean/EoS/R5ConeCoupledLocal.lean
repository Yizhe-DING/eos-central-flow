module
public import EoS.R5ConeCoupledPair

/- Goal: close the prepared stable-coordinate bound at arbitrary phase cap.
   Progress: local pair and sentry estimates for bounded-depth propagation.
   Next: finite-horizon stopping argument. -/
@[expose] public section
noncomputable section
namespace EoS.R5.CoupledPolynomial
open R3.Action R4.Action Set
open scoped ContDiff

/-- A compact phase cap selects the stable cap *before* selecting the small
    step. At zero step the stable output of the pair depends only on the
    physical phase, so the new cap need not depend on a putative bound on
    its own output. -/
theorem stopped_local (φ ψ a : ℝ) : ∃ corr : Phase → ℝ,
    ∀ K E : ℝ, 1 ≤ K → ∃ J L : ℝ, E ≤ J ∧ 1 ≤ L ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1/L → ∀ p : Point, p.1.1 ≠ 0 →
      |Real.log p.1.1| ≤ K → |p.1.2| ≤ K → |p.2| ≤ J →
    let κ := 2*(1+8*(ψ-a^2/2)-18*φ^2)
    let s := step a (3*φ) (4*(ψ-a^2/2)) t p
    let q := step a (3*φ) (4*(ψ-a^2/2)) t s
    s.1.1 ≠ 0 ∧ q.1.1 ≠ 0 ∧ |q.2| ≤ J ∧ |corr p.1| ≤ L ∧ |corr q.1| ≤ L ∧
    |oscArea s.1-oscArea p.1| ≤ L*t ∧
    |(oscArea q.1+t*corr q.1)-Real.exp (2*κ*t^2)*(oscArea p.1+t*corr p.1)| ≤ L*t^3 := by
  obtain ⟨R,sR,law⟩ := corrected_pair_bound φ ψ a
  let C := 3*φ
  let d := 4*(ψ-a^2/2)
  let corr := R4.Action.correction R C
  refine ⟨corr,?_⟩
  intro K E hK
  let P := Icc (-Real.exp K,-K) (Real.exp K,K) ∩ {p : Phase | Real.exp (-K) ≤ |p.1|}
  have cp : IsCompact P := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_fst.abs)
  have nz (p : Phase) (hp : p ∈ P) : p.1 ≠ 0 := abs_pos.mp ((Real.exp_pos _).trans_le hp.2)
  have inP (p : Phase) (hn : p.1 ≠ 0) (hl : |Real.log p.1| ≤ K) (hu : |p.2| ≤ K) : p ∈ P := by
    obtain ⟨lo,hi⟩ := abs_le.mp hl
    have low := Real.exp_le_exp.mpr lo
    have high := Real.exp_le_exp.mpr hi
    rw [Real.exp_log_eq_abs hn] at low high
    exact ⟨⟨⟨(abs_le.mp high).1,(abs_le.mp hu).1⟩,(abs_le.mp high).2,(abs_le.mp hu).2⟩,low⟩
  let s (z : ℝ × Point) := step a C d z.1 z.2
  let q (z : ℝ × Point) := step a C d z.1 (s z)
  let stable (p : Phase) := 2*a*p.1^2*(p.2-C*p.1)
  have s0 (p : Point) : (s (0,p)).1 = (-p.1.1,p.1.2) := by simp [s,step]
  have q0 (p : Point) : (q (0,p)).1 = p.1 := by simp [q,s,step]
  have qst (p : Point) : (q (0,p)).2 = stable p.1 := by dsimp [q,s,step,increment,stable]; ring
  have ss : ContDiff ℝ ∞ s := by unfold s step increment; fun_prop
  have sq : ContDiff ℝ ∞ q := by unfold q step increment; fun_prop
  have sc : Continuous stable := by unfold stable; fun_prop
  obtain ⟨A,hA⟩ := cp.bddAbove_image sc.abs.continuousOn
  let J := max E (A+1)
  let S := P ×ˢ Icc (-J) J
  have cs : IsCompact S := cp.prod isCompact_Icc
  have clean (p : Point) (hp : p ∈ S) : p.1.1 ≠ 0 := nz _ hp.1
  let U := {z : ℝ × Point | z.2.1.1 ≠ 0 ∧ (s z).1.1 ≠ 0 ∧ (q z).1.1 ≠ 0}
  have op : IsOpen U := (isOpen_ne_fun continuous_snd.fst.fst continuous_const).inter
    ((isOpen_ne_fun ss.continuous.fst.fst continuous_const).inter (isOpen_ne_fun sq.continuous.fst.fst continuous_const))
  have inside (p : Point) (hp : p ∈ S) : (0,p) ∈ U := by
    have hn := clean _ hp
    exact ⟨hn,by rw [s0]; exact neg_ne_zero.mpr hn,by rwa [q0]⟩
  let base (z : ℝ × Point) := z.2.1
  have smoothA {g : ℝ × Point → Phase} (sg : ContDiff ℝ ∞ g) (ng : ∀ z ∈ U, (g z).1 ≠ 0) :
      ContDiffOn ℝ ∞ (fun z => oscArea (g z)) U := by
    let frame' (z : ℝ × Point) : CircleState := (1,Real.log (g z).1,(g z).2)
    have sf : ContDiffOn ℝ ∞ frame' U := contDiffOn_const.prodMk
      ((sg.fst.contDiffOn.log ng).prodMk sg.snd.contDiffOn)
    exact physical_differentials.1.comp sf (fun z _ => frame_in (g z))
  have smoothC {g : ℝ × Point → Phase} (sg : ContDiff ℝ ∞ g) (ng : ∀ z ∈ U, (g z).1 ≠ 0) :
      ContDiffOn ℝ ∞ (fun z => corr (g z)) U := by
    let frame' (z : ℝ × Point) : CircleState := (1,Real.log (g z).1,(g z).2)
    have sf : ContDiffOn ℝ ∞ frame' U := contDiffOn_const.prodMk
      ((sg.fst.contDiffOn.log ng).prodMk sg.snd.contDiffOn)
    have maps : MapsTo frame' U positiveCylinder := fun z _ => frame_in (g z)
    have r := sR.comp sf maps
    have hh := physical_differentials.2.1.comp sf maps
    have force' : ContDiffOn ℝ ∞ (fun z => force (g z).1) U := by unfold force; fun_prop
    exact r.sub (((((hh.mul force').mul contDiffOn_const).mul sg.fst.contDiffOn).div_const 2))
  have cb : ContDiff ℝ ∞ base := contDiff_snd.fst
  have n0 : ∀ z ∈ U, (base z).1 ≠ 0 := fun _ hz => hz.1
  have n1 : ∀ z ∈ U, (s z).1.1 ≠ 0 := fun _ hz => hz.2.1
  have n2 : ∀ z ∈ U, (q z).1.1 ≠ 0 := fun _ hz => hz.2.2
  let jump (z : ℝ × Point) := oscArea (s z).1-oscArea (base z)
  have sj : ContDiffOn ℝ ∞ jump U := (smoothA ss.fst n1).sub (smoothA cb n0)
  obtain ⟨A₁,ha₁,jb⟩ := compact_flat op cs inside sj 1 (by
    intro p hp j hj
    have : j = 0 := by omega
    subst j
    simp [timeJet,jump,s0,base,oscArea,frame,Real.log_neg_eq_log])
  obtain ⟨A₂,ha₂,c0⟩ := compact_flat op cs inside (smoothC cb n0) 0 (by omega)
  obtain ⟨A₃,ha₃,c2⟩ := compact_flat op cs inside (smoothC sq.fst n2) 0 (by omega)
  let change (z : ℝ × Point) := (q z).2-stable z.2.1
  have sChange : ContDiffOn ℝ ∞ change U := by unfold change stable; fun_prop
  obtain ⟨A₄,ha₄,st⟩ := compact_flat op cs inside sChange 1 (by
    intro p hp j hj
    have : j = 0 := by omega
    subst j
    simp [timeJet,change,qst])
  obtain ⟨A₅,ha₅,lb⟩ := law S cs clean
  let L := A₁+A₂+A₃+A₄+A₅
  have hL : 1 ≤ L := by dsimp [L]; linarith
  refine ⟨J,L,le_max_left ..,hL,?_⟩
  intro t ht hs' p hn hl hu he
  have member : p ∈ S := ⟨inP _ hn hl hu,abs_le.mp he⟩
  have small (A' : ℝ) (h : 1 ≤ A') (h' : A' ≤ L) : t ≤ 1/A' :=
    hs'.trans (one_div_le_one_div_of_le (by linarith) h')
  have j := jb t p ht (small _ ha₁ (by dsimp [L]; linarith)) member
  have i := (c0 t p ht (small _ ha₂ (by dsimp [L]; linarith)) member).2
  have o := (c2 t p ht (small _ ha₃ (by dsimp [L]; linarith)) member).2
  have h4 := small _ ha₄ (by dsimp [L]; linarith)
  have st' := (st t p ht h4 member).2
  have rate := lb t p ht (small _ ha₅ (by dsimp [L]; linarith)) member
  have span : |(q (t,p)).2-stable p.1| ≤ 1 := by
    have h := (le_div_iff₀ (by linarith : 0 < A₄)).mp h4
    dsimp [change] at st'; nlinarith only [st',h]
  have bound : |(q (t,p)).2| ≤ J := by
    have v := hA (mem_image_of_mem _ member.1)
    have tri := abs_add_le ((q (t,p)).2-stable p.1) (stable p.1)
    rw [sub_add_cancel] at tri
    exact (by linarith : |(q (t,p)).2| ≤ A+1).trans (le_max_right ..)
  refine ⟨j.1.2.1,rate.1,bound,?_,?_,?_,?_⟩
  · simp only [pow_zero,mul_one] at i; exact i.trans (by dsimp [L]; linarith)
  · simp only [pow_zero,mul_one] at o; exact o.trans (by dsimp [L]; linarith)
  · simpa only [pow_one] using j.2.trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith : A₁ ≤ L) (pow_nonneg ht 1))
  · exact rate.2.trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (pow_nonneg ht 3))

#print axioms stopped_local
end EoS.R5.CoupledPolynomial

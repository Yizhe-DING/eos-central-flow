module

public import EoS.R5FlatDivision
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/- For a scalar normal and arbitrary real normed valley space, construct
   approximate invariant graphs of any finite order under a moving base map. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Graph
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Phase (V : Type*) := ℝ × V
abbrev Domain (V : Type*) := ℝ × V × ℝ

/-- The actual normal derivative at (0,y,0), in the positive scalar coordinate. -/
def multiplier (X : Domain V → ℝ) (y : V) := fderiv ℝ X (0,y,0) (0,0,1)

def defect (Y : Domain V → V) (X : Domain V → ℝ) (B : Phase V → ℝ) (p : Phase V) :=
  X (p.1,p.2,B p) - B (p.1,Y (p.1,p.2,B p))

private theorem multiplier_smooth {X : Domain V → ℝ} (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (multiplier X) := by
  let loc (y : V) : Domain V := (0,y,0)
  have hc : ContDiff ℝ ∞ loc := contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  exact ((hX.fderiv_right (m:=∞) (by simp)).comp hc).clm_apply contDiff_const

private theorem defect_smooth {Y : Domain V → V} {X : Domain V → ℝ} {B : Phase V → ℝ}
    (hY : ContDiff ℝ ∞ Y) (hX : ContDiff ℝ ∞ X) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (defect Y X B) := by
  have hc := contDiff_fst.prodMk (contDiff_snd.prodMk hB)
  exact (hX.comp hc).sub (hB.comp (contDiff_fst.prodMk (hY.comp hc)))

/-- Freeze the graph at B, and change its normal argument by a*c(y).
The correction to the output graph uses the actual updated valley coordinate. -/
private def shifted (Y : Domain V → V) (X : Domain V → ℝ) (B : Phase V → ℝ)
    (c : V → ℝ) (p : ℝ × Phase V) :=
  let z := B p.2+p.1*c p.2.2
  X (p.2.1,p.2.2,z)-B (p.2.1,Y (p.2.1,p.2.2,z))

private theorem shifted_smooth {Y : Domain V → V} {X : Domain V → ℝ} {B : Phase V → ℝ}
    {c : V → ℝ} (hY : ContDiff ℝ ∞ Y) (hX : ContDiff ℝ ∞ X)
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (shifted Y X B c) := by
  have hz : ContDiff ℝ ∞ (fun p : ℝ × Phase V => B p.2 + p.1*c p.2.2) :=
    (hB.comp contDiff_snd).add (contDiff_fst.mul (hc.comp contDiff_snd.snd))
  have loc := contDiff_snd.fst.prodMk (contDiff_snd.snd.prodMk hz)
  exact (hX.comp loc).sub (hB.comp (contDiff_snd.fst.prodMk (hY.comp loc)))

private theorem time_slice {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × W → ℝ} (hf : ContDiff ℝ ∞ f) (z : W) :
    HasDerivAt (fun a : ℝ => f (a,z)) (fderiv ℝ f (0,z) (1,0)) 0 := by
  have act := ((hf.differentiable (by simp)) (0,z)).hasFDerivAt
  have line := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) z)
  exact act.comp_hasDerivAt 0 line

private theorem shifted_slope {Y : Domain V → V} {X : Domain V → ℝ} {B : Phase V → ℝ}
    {c : V → ℝ} (hY : ContDiff ℝ ∞ Y) (hX : ContDiff ℝ ∞ X)
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (zeroB : ∀ y, B (0,y)=0) (y : V) :
    fderiv ℝ (shifted Y X B c) (0,0,y) (1,0) = c y * multiplier X y := by
  have left := time_slice (shifted_smooth hY hX hB hc) (0,y)
  have line : HasDerivAt (fun a : ℝ => ((0,y,a*c y) : Domain V)) (0,0,c y) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (by
      simpa using (hasDerivAt_id (0:ℝ)).mul_const (c y)))
  have act := ((hX.differentiable (by simp)) ((0,y,0):Domain V)).hasFDerivAt
  have right : HasDerivAt (fun a : ℝ => X (0,y,a*c y)) (fderiv ℝ X (0,y,0) (0,0,c y)) 0 :=
    (by simpa using act : HasFDerivAt X (fderiv ℝ X (0,y,0)) (0,y,0*c y)).comp_hasDerivAt 0 line
  have eq : fderiv ℝ (shifted Y X B c) (0,0,y) (1,0) = fderiv ℝ X (0,y,0) (0,0,c y) :=
    (by simpa [shifted,zeroB] using left :
      HasDerivAt (fun a : ℝ => X (0,y,a*c y)) _ 0).unique right
  rw [eq,multiplier,show ((0,0,c y):Domain V) = c y • (0,0,1) by simp]
  exact map_smul _ _ _

def coefficient (X : Domain V → ℝ) (R : Phase V → ℝ) (y : V) :=
  R (0,y)/(1-multiplier X y)

def liftGraph (B : Phase V → ℝ) (c : V → ℝ) (n : ℕ) (p : Phase V) :=
  B p+p.1^n*c p.2

private theorem lift_smooth {B : Phase V → ℝ} {c : V → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (n : ℕ) :
    ContDiff ℝ ∞ (liftGraph B c n) :=
  hB.add ((contDiff_fst.pow n).mul (hc.comp contDiff_snd))

/-- One normal-form correction for the invariance defect. The smooth quotient
is global, including t=0. No bound on a number of discrete iterates is needed. -/
theorem raise_order {Y : Domain V → V} {X : Domain V → ℝ}
    (hY : ContDiff ℝ ∞ Y) (hX : ContDiff ℝ ∞ X) (Y0 : ∀ y, Y (0,y,0)=y)
    (nonres : ∀ y, multiplier X y ≠ 1) {B R : Phase V → ℝ} (hB : ContDiff ℝ ∞ B)
    (hR : ContDiff ℝ ∞ R) (B0 : ∀ y, B (0,y)=0) (n : ℕ) (hn : 0<n)
    (old : ∀ t y, defect Y X B (t,y)=t^n*R (t,y)) :
    let G := liftGraph B (coefficient X R) n
    ContDiff ℝ ∞ G ∧ (∀ y, G (0,y)=0) ∧ ∃ R' : Phase V → ℝ, ContDiff ℝ ∞ R' ∧
      ∀ t y, defect Y X G (t,y)=t^(n+1)*R' (t,y) := by
  let c := coefficient X R
  let G := liftGraph B c n
  let K := Division.quotient (shifted Y X B c)
  let next (p : Phase V) := Y (p.1,p.2,G p)
  let Q (p : Phase V) := R p + K (p.1^n,p) - c (next p)
  have hc : ContDiff ℝ ∞ c := by
    exact (hR.comp (contDiff_const.prodMk contDiff_id)).div
      (contDiff_const.sub (multiplier_smooth hX)) (fun y => sub_ne_zero.mpr (nonres y).symm)
  have hG := lift_smooth hB hc n
  have G0 (y : V) : G (0,y) = 0 := by simp [G,liftGraph,B0,zero_pow hn.ne']
  have hS := shifted_smooth hY hX hB hc
  have hK := Division.quotient_smooth hS
  have hnext : ContDiff ℝ ∞ next := hY.comp (contDiff_fst.prodMk (contDiff_snd.prodMk hG))
  have hQ : ContDiff ℝ ∞ Q := (hR.add (hK.comp ((contDiff_fst.pow n).prodMk contDiff_id))).sub (hc.comp hnext)
  have Q0 (y : V) : Q (0,y) = 0 := by
    dsimp only [Q,next]
    rw [zero_pow hn.ne',G0,Y0]
    change R (0,y) + Division.quotient (shifted Y X B c) (0,0,y) - c y = 0
    rw [Division.quotient_zero,shifted_slope hY hX hB hc B0]
    unfold c coefficient
    field_simp [sub_ne_zero.mpr (nonres y).symm]
    ring
  refine ⟨hG,G0,Division.quotient Q,Division.quotient_smooth hQ,?_⟩
  intro t y
  have inc := Division.factor hS (t^n) (t,y)
  have divQ := Division.factor hQ t y
  rw [Q0,sub_zero] at divQ
  change Q (t,y) = t*Division.quotient Q (t,y) at divQ
  have base : shifted Y X B c (0,t,y) = defect Y X B (t,y) := by simp [shifted,defect]
  rw [base,old] at inc
  change shifted Y X B c (t^n,t,y) - t^n*R (t,y) = t^n*K (t^n,t,y) at inc
  have liftEq : defect Y X G (t,y) = shifted Y X B c (t^n,t,y) - t^n*c (next (t,y)) := by
    unfold defect shifted next
    dsimp only
    change _ - (B _ + _ * _) = _ - B _ - _ * _
    rw [sub_add_eq_sub_sub]
    rfl
  calc
    _ = t^n*Q (t,y) := by rw [liftEq]; dsimp only [Q]; linear_combination inc
    _ = _ := by rw [divQ,pow_succ]; ring

/-- Finite-order invariant graphs, for an arbitrary valley dimension and a
single nonresonant normal multiplier. The residual is an exact smooth multiple
of t^(N+1), evaluated after updating the true base variable. -/
theorem arbitrary_order_graph {Y : Domain V → V} {X : Domain V → ℝ}
    (hY : ContDiff ℝ ∞ Y) (hX : ContDiff ℝ ∞ X) (Y0 : ∀ y, Y (0,y,0)=y)
    (X0 : ∀ y, X (0,y,0)=0) (nonres : ∀ y, multiplier X y ≠ 1) (N : ℕ) :
    ∃ B R : Phase V → ℝ, ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ R ∧ (∀ y, B (0,y)=0) ∧
      ∀ t y, defect Y X B (t,y)=t^(N+1)*R (t,y) := by
  induction N with
  | zero =>
    let B : Phase V → ℝ := fun _ => 0
    have hB : ContDiff ℝ ∞ B := contDiff_const
    have hD := defect_smooth hY hX hB
    refine ⟨B,Division.quotient (defect Y X B),hB,Division.quotient_smooth hD,fun _ => rfl,?_⟩
    intro t y
    have fact := Division.factor hD t y
    have zero : defect Y X B (0,y)=0 := by simp [defect,B,X0]
    simpa only [zero,sub_zero,zero_add,pow_one,smul_eq_mul] using fact
  | succ N ih =>
    obtain ⟨B,R,hB,hR,B0,fac⟩ := ih
    obtain ⟨hg,g0,Q,hQ,step⟩ := raise_order hY hX Y0 nonres hB hR B0 (N+1) (by omega) fac
    exact ⟨_,Q,hg,hQ,g0,step⟩

/-- Uniform power bound over a compact set of parameter/valley pairs. -/
theorem compact_defect_bound {Y : Domain V → V} {X : Domain V → ℝ} {B R : Phase V → ℝ}
    (hR : ContDiff ℝ ∞ R) (n : ℕ) {K : Set (Phase V)} (hK : IsCompact K)
    (fac : ∀ p ∈ K, defect Y X B p=p.1^n*R p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, |defect Y X B p| ≤ C*|p.1|^n := by
  obtain ⟨C,bd⟩ := hK.exists_bound_of_continuousOn hR.continuous.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro p hp
  rw [fac p hp,abs_mul,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right ((bd p hp).trans (le_max_left _ _)) (by positivity)

private theorem multiplier_deriv {X : Domain V → ℝ} (hX : ContDiff ℝ ∞ X) (y : V) :
    multiplier X y = deriv (fun x => X (0,y,x)) 0 := by
  have line : HasDerivAt (fun x : ℝ => ((0,y,x) : Domain V)) (0,0,1) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  exact ((((hX.differentiable (by simp)) (0,y,0)).hasFDerivAt.comp_hasDerivAt 0 line).deriv).symm

/-- Smoothly truncate only the INPUT base point to a ball in the original chart.
On a smaller ball both updates, including the output base coordinate, are unchanged. -/
private theorem localize_base [HasContDiffBump V] {U : Set V} (op : IsOpen U) {y₀ : V}
    (inside : y₀ ∈ U) :
    ∃ (P : V → V) (r : ℝ), ContDiff ℝ ∞ P ∧ 0 < r ∧
      (∀ y, P y ∈ U) ∧ ∀ y ∈ Metric.ball y₀ r, P y = y := by
  obtain ⟨a,ha,subU⟩ := Metric.isOpen_iff.mp op y₀ inside
  let χ : ContDiffBump y₀ := ⟨a/2,a,half_pos ha,half_lt_self ha⟩
  let P (y : V) := χ y • (y-y₀) + y₀
  refine ⟨P,a/2,(χ.contDiff.smul (contDiff_id.sub contDiff_const)).add contDiff_const,half_pos ha,?_,?_⟩
  · intro y
    by_cases h : y ∈ Metric.ball y₀ a
    · apply subU
      rw [Metric.mem_ball,dist_eq_norm]
      change ‖χ y • (y-y₀)+y₀-y₀‖ < a
      rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt (mem_ball_iff_norm.mp h)
    · have off : χ y = 0 := χ.zero_of_le_dist (le_of_not_gt h)
      simpa [P,off] using inside
  · intro y hy
    have one : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [P,one]

/-- At each point of an open Euclidean chart it is enough to impose the
zero-section and nonresonance conditions on the chart. The smaller ball is
common to all orders N and there is no restriction on the updated Y value. -/
theorem local_arbitrary_order_graph [HasContDiffBump V] {Y : Domain V → V} {X : Domain V → ℝ}
    (hY : ContDiff ℝ ∞ Y) (hX : ContDiff ℝ ∞ X) {U : Set V} (op : IsOpen U)
    (Y0 : ∀ y ∈ U, Y (0,y,0)=y) (X0 : ∀ y ∈ U, X (0,y,0)=0)
    (nonres : ∀ y ∈ U, multiplier X y ≠ 1) (y₀ : V) (inside : y₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball y₀ r ⊆ U ∧ ∀ N : ℕ,
    ∃ B R : Phase V → ℝ, ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ R ∧ (∀ y, B (0,y)=0) ∧
      ∀ t y, y ∈ Metric.ball y₀ r → defect Y X B (t,y)=t^(N+1)*R (t,y) := by
  obtain ⟨P,r,hP,hr,Pmem,Pid⟩ := localize_base op inside
  let loc (p : Domain V) : Domain V := (p.1,P p.2.1,p.2.2)
  let Y' (p : Domain V) := Y (loc p)-P p.2.1+p.2.1
  let X' (p : Domain V) := X (loc p)
  have hl : ContDiff ℝ ∞ loc := contDiff_fst.prodMk ((hP.comp contDiff_snd.fst).prodMk contDiff_snd.snd)
  have hY' : ContDiff ℝ ∞ Y' :=
    ((hY.comp hl).sub (hP.comp contDiff_snd.fst)).add contDiff_snd.fst
  have hX' : ContDiff ℝ ∞ X' := hX.comp hl
  have mEq (y : V) : multiplier X' y = multiplier X (P y) := by
    rw [multiplier_deriv hX',multiplier_deriv hX]
  refine ⟨r,hr,fun y hy => Pid y hy ▸ Pmem y,?_⟩
  intro N
  obtain ⟨B,R,hB,hR,B0,fac⟩ := arbitrary_order_graph hY' hX'
    (fun y => by simp [Y',loc,Y0 (P y) (Pmem y)]) (fun y => X0 (P y) (Pmem y))
    (fun y => mEq y ▸ nonres (P y) (Pmem y)) N
  refine ⟨B,R,hB,hR,B0,?_⟩
  intro t y hy
  simpa [defect,X',Y',loc,Pid y hy] using fac t y

#print axioms raise_order
#print axioms arbitrary_order_graph
#print axioms compact_defect_bound
#print axioms local_arbitrary_order_graph

end EoS.R5.Flat.Graph

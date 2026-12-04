module
public import EoS.R5FlatMixedGraph
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.MixedGraph
open scoped ContDiff
open Set Metric
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X]

/-- The order-one motion in the parameter and stable directions has already
been removed from the critical output at x=0. -/
def Centered (F : Chart Y X) (U : Set Y) : Prop :=
  ∀ y ∈ U, HasFDerivAt (fun p : Param X => F.normal ((y,p),0)) (0 : Param X →L[ℝ] ℝ) 0

/-- Starting with the zero graph, at least two powers are needed in every
correction for a centered chart. This remains uniform over the joint ε,w ray. -/
theorem centered_order (F : Chart Y X) {m S} (J : Jets F m S univ) (cen : Centered F univ) (N : ℕ) :
    ∃ (B : Base Y X → ℝ) (R H : Ray Y X → ℝ), ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ R ∧
      ContDiff ℝ ∞ H ∧ (∀ y, B (y,0)=0) ∧ Factored F B (N+2) R ∧
      ∀ t y p, B (y,t • p)=t^2*H (t,y,p) := by
  induction N with
  | zero =>
    let B : Base Y X → ℝ := fun _ => 0
    let f (z : Ray Y X) := F.normal (radial z,0)
    have hr : ContDiff ℝ ∞ (radial (Y:=Y) (X:=X)) := contDiff_snd.fst.prodMk (contDiff_fst.smul contDiff_snd.snd)
    have hf : ContDiff ℝ ∞ f := F.snormal.comp (hr.prodMk contDiff_const)
    refine ⟨B,Division.remainder f 2,fun _ => 0,contDiff_const,Division.remainder_smooth hf 2,
      contDiff_const,fun _ => rfl,?_,by simp [B]⟩
    intro t y p
    have zf : f (0,y,p)=0 := by simp [f,radial,J.normal0 y (mem_univ _)]
    have zero1 : Division.remainder f 1 (0,y,p)=0 := by
      change Division.quotient f (0,y,p)=0
      rw [Division.quotient_zero]
      have ray : HasDerivAt (fun t : ℝ => t • p) p 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const p
      have d := (((hf.differentiable (by simp)) (0,y,p)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (y,p))))
      have ht := ((by simpa using cen y (mem_univ _) : HasFDerivAt (fun p => F.normal ((y,p),0)) 0 ((0:ℝ) • p))).comp_hasDerivAt 0 ray
      simpa using d.unique ht
    have tay := Division.finite_factor hf 2 t (y,p)
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero1] at tay
    change f (t,y,p)=0+t^0 • f (0,y,p)+t^1 • (0:ℝ)+t^2 • Division.remainder f 2 (t,y,p) at tay
    simpa [f,defect,raw,B,radial,zf] using (show f (t,y,p)=t^2*Division.remainder f 2 (t,y,p) by simpa [zf] using tay)
  | succ N ih =>
    obtain ⟨B,R,H,hB,hR,hH,B0,fac,quad⟩ := ih
    obtain ⟨T,Q,hT,hQ,_,hG,G0,newfac⟩ := raise_order F J hB hR B0 (N+2) (by omega) fac
    let V := fun z : Base Y X => diag T z
    let E := StableForm (Param X) (N+2)
    let ev := (ContinuousLinearMap.id ℝ E).flipMultilinear
    have smoothEv : ContDiff ℝ ∞ ev := ContinuousMultilinearMap.contDiff (𝕜:=ℝ)
      (ι:=Fin (N+2)) (E:=fun _ => Param X) (F:=E →L[ℝ] ℝ) ev
    have hV : ContDiff ℝ ∞ V := (smoothEv.comp (contDiff_pi.mpr fun _ => contDiff_snd)).clm_apply (hT.comp contDiff_fst)
    let H' (z : Ray Y X) := H z+z.1^N*V z.2
    have hH' : ContDiff ℝ ∞ H' := hH.add ((contDiff_fst.pow N).mul (hV.comp contDiff_snd))
    refine ⟨_,Q,H',hG,hQ,hH',G0,newfac,?_⟩
    intro t y p
    have scale := (T y).map_smul_univ (fun _ => t) (fun _ => p)
    change B (y,t • p)+diag T (y,t • p)=t^2*(H (t,y,p)+t^N*diag T (y,p))
    rw [quad,show diag T (y,t • p)=t^(N+2)*diag T (y,p) by simpa [diag] using scale,pow_add]
    ring

/-- A smooth map into U which equals the identity on the smaller ball, used
only on the input valley point. -/
theorem retract [HasContDiffBump Y] {U : Set Y} (op : IsOpen U) (y₀ : Y) (hy : y₀ ∈ U) :
    ∃ (P : Y → Y) (r : ℝ), ContDiff ℝ ∞ P ∧ 0 < r ∧ (∀ y, P y ∈ U) ∧ ∀ y ∈ ball y₀ r, P y=y := by
  obtain ⟨a,ha,sub⟩ := Metric.isOpen_iff.mp op y₀ hy
  let χ : ContDiffBump y₀ := ⟨a/2,a,half_pos ha,half_lt_self ha⟩
  let P (y : Y) := χ y • (y-y₀)+y₀
  refine ⟨P,a/2,(χ.contDiff.smul (contDiff_id.sub contDiff_const)).add contDiff_const,half_pos ha,?_,?_⟩
  · intro y
    by_cases h : y ∈ ball y₀ a
    · apply sub
      rw [mem_ball,dist_eq_norm]
      change ‖χ y • (y-y₀)+y₀-y₀‖ < a
      rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt (mem_ball_iff_norm.mp h)
    · have off : χ y=0 := χ.zero_of_le_dist (le_of_not_gt h)
      simpa [P,off] using hy
  · intro y hy
    have one : χ y=1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [P,one]

/-- The input base ball is chosen once for all orders. Output base and stable
parameters in the defect are the true nonlinear chart outputs. -/
theorem local_centered_order [HasContDiffBump Y] (F : Chart Y X) {m S U} (op : IsOpen U)
    (J : Jets F m S U) (cen : Centered F U) (y₀ : Y) (hy₀ : y₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball y₀ r ⊆ U ∧ ∀ N : ℕ,
    ∃ (B : Base Y X → ℝ) (R H : Ray Y X → ℝ), ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ H ∧
      (∀ y, B (y,0)=0) ∧ (∀ t y p, B (y,t • p)=t^2*H (t,y,p)) ∧
      ∀ t y p, y ∈ ball y₀ r → defect F B (y,t • p)=t^(N+2)*R (t,y,p) := by
  obtain ⟨P,r,hP,hr,sub,same⟩ := retract op y₀ hy₀
  let loc (z : State Y X) : State Y X := ((P z.1.1,z.1.2),z.2)
  have hl : ContDiff ℝ ∞ loc := ((hP.comp contDiff_fst.fst).prodMk contDiff_fst.snd).prodMk contDiff_snd
  let G : Chart Y X := {
    normal := F.normal ∘ loc
    snormal := F.snormal.comp hl
    move := fun z => ((F.move (loc z)).1-P z.1.1+z.1.1,(F.move (loc z)).2)
    smove := (((F.smove.comp hl).fst.sub (hP.comp contDiff_fst.fst)).add contDiff_fst.fst).prodMk (F.smove.comp hl).snd
  }
  have J' : Jets G (m ∘ P) (S ∘ P) univ := {
    move0 := fun y _ => by simp [G,loc,J.move0 (P y) (sub y)]
    normal0 := fun y _ => J.normal0 _ (sub y)
    critical := fun y _ => J.critical _ (sub y)
    stable := fun y _ => J.stable _ (sub y)
    sm := J.sm.comp hP.contDiffOn (fun y _ => sub y)
    sS := J.sS.comp hP.contDiffOn (fun y _ => sub y)
    gap := fun y _ => J.gap _ (sub y)
  }
  have cen' : Centered G univ := fun y _ => cen _ (sub y)
  refine ⟨r,hr,fun y hy => same y hy ▸ sub y,?_⟩
  intro N
  obtain ⟨B,R,H,hB,hR,hH,B0,fac,quad⟩ := centered_order G J' cen' N
  refine ⟨B,R,H,hB,hR,hH,B0,quad,?_⟩
  intro t y p hy
  simpa [defect,raw,G,loc,same y hy] using fac t y p

/-- Physical errors on a compact valley set, with the original joint direction
p=(ε,w) of norm at most one. The constants are independent of its direction. -/
theorem compact_centered_bounds [HasContDiffBump Y] [FiniteDimensional ℝ X]
    (F : Chart Y X) {m S U} (op : IsOpen U) (J : Jets F m S U) (cen : Centered F U)
    (y₀ : Y) (hy₀ : y₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball y₀ r ⊆ U ∧ ∀ N : ℕ,
    ∃ B : Base Y X → ℝ, ContDiff ℝ ∞ B ∧ (∀ y, B (y,0)=0) ∧
      ∀ K : Set Y, IsCompact K → K ⊆ ball y₀ r → ∃ C : ℝ, 0 ≤ C ∧
        ∀ y ∈ K, ∀ p : Param X, ‖p‖ ≤ 1 →
        |B (y,p)| ≤ C*‖p‖^2 ∧ |defect F B (y,p)| ≤ C*‖p‖^(N+2) := by
  obtain ⟨r,hr,inU,all⟩ := local_centered_order F op J cen y₀ hy₀
  refine ⟨r,hr,inU,?_⟩
  intro N
  obtain ⟨B,R,H,hB,hR,hH,B0,quad,fac⟩ := all N
  refine ⟨B,hB,B0,?_⟩
  intro K hK small
  let Z : Set (Ray Y X) := Icc 0 1 ×ˢ (K ×ˢ closedBall 0 1)
  have compactZ : IsCompact Z := isCompact_Icc.prod (hK.prod (isCompact_closedBall _ _))
  obtain ⟨D,hD⟩ := compactZ.exists_bound_of_continuousOn hH.continuous.continuousOn
  obtain ⟨E,hE⟩ := compactZ.exists_bound_of_continuousOn hR.continuous.continuousOn
  let C := max (max D E) 0
  refine ⟨C,le_max_right ..,?_⟩
  intro y hy p hp
  let u := ‖p‖⁻¹ • p
  have unit : ‖u‖ ≤ 1 := by
    by_cases ne : p = 0
    · simp [u,ne]
    · simp [u,norm_smul,norm_ne_zero_iff.mpr ne]
  have eqn : ‖p‖ • u = p := by
    by_cases ne : p = 0
    · simp [ne]
    · simp [u,smul_smul,norm_ne_zero_iff.mpr ne]
  have inside : (‖p‖,y,u) ∈ Z := ⟨⟨norm_nonneg _,hp⟩,hy,by simpa [mem_closedBall] using unit⟩
  have hH' : |H (‖p‖,y,u)| ≤ C := (hD _ inside).trans ((le_max_left ..).trans (le_max_left ..))
  have hR' : |R (‖p‖,y,u)| ≤ C := (hE _ inside).trans ((le_max_right ..).trans (le_max_left ..))
  have b := quad ‖p‖ y u
  have f := fac ‖p‖ y u (small hy)
  rw [eqn] at b f
  rw [b,f,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
    mul_comm C _,mul_comm C _]
  exact ⟨mul_le_mul_of_nonneg_left hH' (sq_nonneg _),mul_le_mul_of_nonneg_left hR' (by positivity)⟩

#print axioms retract
#print axioms compact_centered_bounds
#print axioms centered_order
#print axioms local_centered_order
end EoS.R5.Flat.MixedGraph

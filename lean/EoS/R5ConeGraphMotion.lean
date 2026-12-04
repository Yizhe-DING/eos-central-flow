module
public import EoS.R5ConeSlavedGraph

/- Target: transport the explicit slaved graph when the critical amplitude
flips and the footpoint moves. Progress: sign-invariant smooth coefficients
and a uniform compact transport estimate. Next: insert the true update. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Slaving
open Flat Flat.Spectrum Set Filter
open scoped ContDiff Topology
variable {m q : ℕ}

private abbrev N (q : ℕ) := Vec (q+1)

private def cubic (D : Flat.Data m q) (y : Vec m) (v : N q) :=
  grad (fun z => hess (fun x => D.g (y,x)) z v v) 0

private theorem cubic_smooth (D : Flat.Data m q) :
    ContDiff ℝ ∞ (fun p : Pt m q => cubic D p.1 p.2) := by
  let G (p : Pt m q) := fderiv ℝ (fun x => D.g (p.1,x)) p.2
  have smG : ContDiff ℝ ∞ G := by
    apply ContDiff.fderiv (m:=∞) (n:=∞) (f:=fun (p : Pt m q) x => D.g (p.1,x))
      (g:=Prod.snd) _ contDiff_snd (by simp)
    exact D.smoothG.comp (contDiff_fst.fst.prodMk contDiff_snd)
  let H (p : Pt m q) := fderiv ℝ (fun x => G (p.1,x)) p.2
  have smH : ContDiff ℝ ∞ H := by
    apply ContDiff.fderiv (m:=∞) (n:=∞) (f:=fun (p : Pt m q) x => G (p.1,x))
      (g:=Prod.snd) _ contDiff_snd (by simp)
    exact smG.comp (contDiff_fst.fst.prodMk contDiff_snd)
  let f (z : Pt m q × N q) := H (z.1.1,z.2) z.1.2 z.1.2
  have smf : ContDiff ℝ ∞ f :=
    ((smH.comp (contDiff_fst.fst.prodMk contDiff_snd)).clm_apply contDiff_fst.snd).clm_apply contDiff_fst.snd
  have eqn (y : Vec m) (v z : N q) :
      hess (fun x => D.g (y,x)) z v v = f ((y,v),z) := by
    have sc : ContDiff ℝ ∞ (fun x => D.g (y,x)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
    exact SharpStep.second_dir sc z v v
  unfold cubic
  simp_rw [eqn,grad_riesz]
  exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.comp
    (smf.fderiv contDiff_const (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞))

private theorem cubic_neg (D : Flat.Data m q) (y : Vec m) (v : N q) :
    cubic D y (-v) = cubic D y v := by
  have sc : ContDiff ℝ ∞ (fun x => D.g (y,x)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have f (z : N q) : hess (fun x => D.g (y,x)) z (-v) (-v) = hess (fun x => D.g (y,x)) z v v := by
    change SharpStep.dir (SharpStep.dir _ (-v)) (-v) _ = SharpStep.dir (SharpStep.dir _ v) v _
    rw [SharpStep.second_dir sc,SharpStep.second_dir sc]
    simp
  simp only [cubic,f]

theorem cubicVector_smooth (D : Flat.Data m q) : ContDiffOn ℝ ∞ (cubicVector D) D.openSet := by
  intro y hy
  obtain ⟨U,u,op,mem,_,reg,_,same⟩ := local_unit_eigenvector D y hy
  have su := (reg y mem).contDiffAt (op.mem_nhds mem)
  have sc : ContDiffAt ℝ ∞ (fun z => cubic D z (u z)) y :=
    (cubic_smooth D).contDiffAt.comp y (contDiffAt_id.prodMk su)
  apply (sc.congr_of_eventuallyEq _).contDiffWithinAt
  filter_upwards [op.mem_nhds mem] with z hz
  change cubic D z (D.v z)=cubic D z (u z)
  rcases (same z hz).2.2 with pos|neg
  · rw [pos]
  · rw [neg,cubic_neg]

private theorem inverse_smooth (D : Flat.Data m q) :
    ContDiffOn ℝ ∞ (fun y => (hessian D y).inverse) D.openSet := by
  let G (p : Pt m q) := fderiv ℝ (fun x => D.g (p.1,x)) p.2
  have smG : ContDiff ℝ ∞ G := by
    apply ContDiff.fderiv (m:=∞) (n:=∞) (f:=fun (p : Pt m q) x => D.g (p.1,x))
      (g:=Prod.snd) _ contDiff_snd (by simp)
    exact D.smoothG.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have smH : ContDiff ℝ ∞ (fun y : Vec m => fderiv ℝ (fun x => G (y,x)) 0) :=
    smG.fderiv contDiff_const (by simp)
  have reg : ContDiff ℝ ∞ (hessian D) := contDiff_const.clm_comp smH
  intro y hy
  exact ((VectorCenter.normal_invertible D y hy).contDiffAt_map_inverse (𝕜:=ℝ) (n:=∞)).comp_contDiffWithinAt y (reg.contDiffAt.contDiffWithinAt)

theorem drive_gradient_smooth (D : Flat.Data m q) : ContDiff ℝ ∞ (fun y => VectorCenter.normalGrad D.h (y,0)) := by
  let J (p : Pt m q) := fderiv ℝ (fun x => D.h (p.1,x)) p.2
  have smJ : ContDiff ℝ ∞ J := by
    apply ContDiff.fderiv (m:=∞) (n:=∞) (f:=fun (p : Pt m q) x => D.h (p.1,x))
      (g:=Prod.snd) _ contDiff_snd (by simp)
    exact D.smoothH.comp (contDiff_fst.fst.prodMk contDiff_snd)
  unfold VectorCenter.normalGrad
  simp_rw [grad_riesz]
  exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.comp
      (smJ.comp (contDiff_id.prodMk contDiff_const))

private theorem drive_smooth (D : Flat.Data m q) : ContDiffOn ℝ ∞ (drive D) D.openSet := by
  have g := drive_gradient_smooth D
  exact g.contDiffOn.sub ((topProjector_smooth D).clm_apply g.contDiffOn)

theorem graph_coefficients (D : Flat.Data m q) :
    ContDiffOn ℝ ∞ (graph D 0 1) D.openSet ∧ ContDiffOn ℝ ∞ (graph D 1 0) D.openSet := by
  have sc := cubicVector_smooth D
  have sa : ContDiffOn ℝ ∞ (coupling D) D.openSet :=
    (contDiffOn_const (c:=(1/2:ℝ))).smul (sc.sub ((topProjector_smooth D).clm_apply sc))
  have C := ((inverse_smooth D).clm_apply sa).neg
  have G := ((inverse_smooth D).clm_apply (drive_smooth D)).neg
  change ContDiffOn ℝ ∞ (fun y => graph D 0 1 y) _ ∧ ContDiffOn ℝ ∞ (fun y => graph D 1 0 y) _
  simpa [graph,force] using And.intro C G

theorem graph_decomposition (D : Flat.Data m q) (ε x : ℝ) (y : Vec m) :
    graph D ε x y = x^2 • graph D 0 1 y + ε • graph D 1 0 y := by
  simp [graph,force,map_smul,smul_neg,add_comm]

private theorem compact_lip {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Y → Z} {S : Set Y} (hs : IsCompact S)
    (smooth : ∀ y ∈ S, ContDiffAt ℝ ∞ f y) :
    ∃ L, LipschitzOnWith L f S := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  intro y hy
  obtain ⟨L,V,mem,lip⟩ := ((smooth y hy).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  exact ⟨L,V,mem_nhdsWithin_of_mem_nhds mem,lip⟩

/-- Only variation of x² matters. No alignment of the eigenline signs at the
two footpoints occurs in the estimate. -/
theorem graph_motion (D : Flat.Data m q) {S : Set (Vec m)} (hs : IsCompact S) (sub : S ⊆ D.openSet) :
    ∃ L : ℝ, 0 < L ∧ ∀ y ∈ S, ∀ z ∈ S, ∀ x x' ε : ℝ, 0 ≤ ε →
      ‖graph D ε x' z - graph D ε x y‖ ≤ L*(|x'^2-x^2| + (ε+x^2)*‖z-y‖) := by
  obtain ⟨sc,sg⟩ := graph_coefficients D
  obtain ⟨P,hP⟩ := compact_lip hs (fun y hy => (sc y (sub hy)).contDiffAt (D.isOpen.mem_nhds (sub hy)))
  obtain ⟨Q,hQ⟩ := compact_lip hs (fun y hy => (sg y (sub hy)).contDiffAt (D.isOpen.mem_nhds (sub hy)))
  obtain ⟨J,hJ⟩ := hs.bddAbove_image ((sc.continuousOn.mono sub).norm)
  let L := max (max 1 J) (max (P:ℝ) (Q:ℝ))
  have jL : J ≤ L := (le_max_right ..).trans (le_max_left ..)
  have pL : (P:ℝ) ≤ L := (le_max_left ..).trans (le_max_right ..)
  have qL : (Q:ℝ) ≤ L := (le_max_right ..).trans (le_max_right ..)
  refine ⟨L,lt_of_lt_of_le zero_lt_one ((le_max_left ..).trans (le_max_left ..)),?_⟩
  intro y hy z hz x x' ε he
  let c := graph D 0 1
  let b := graph D 1 0
  have eqn : graph D ε x' z - graph D ε x y =
      (x'^2-x^2) • c z + (x^2 • (c z-c y) + ε • (b z-b y)) := by
    rw [graph_decomposition D ε x' z,graph_decomposition D ε x y]
    dsimp [c,b]
    rw [sub_smul,smul_sub,smul_sub]; abel
  rw [eqn]
  have C := (hJ (mem_image_of_mem _ hz)).trans jL
  have M := (hP.norm_sub_le hz hy).trans (mul_le_mul_of_nonneg_right pL (norm_nonneg _))
  have N := (hQ.norm_sub_le hz hy).trans (mul_le_mul_of_nonneg_right qL (norm_nonneg _))
  calc
    _ ≤ ‖(x'^2-x^2) • c z‖ + (‖x^2 • (c z-c y)‖+‖ε • (b z-b y)‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ |x'^2-x^2| * L + (x^2*(L*‖z-y‖) + ε*(L*‖z-y‖)) := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x),abs_of_nonneg he]
      exact add_le_add (mul_le_mul_of_nonneg_left C (abs_nonneg _))
        (add_le_add (mul_le_mul_of_nonneg_left M (sq_nonneg x)) (mul_le_mul_of_nonneg_left N he))
    _ = _ := by ring

#print axioms cubicVector_smooth
#print axioms graph_coefficients
#print axioms graph_decomposition
#print axioms graph_motion
end EoS.R5.Cone.Slaving

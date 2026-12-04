module

public import EoS.R5FlatScalarGraph

/- Smooth fixed-fibre Cartesian coordinates for the actual GD map. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Flat.LocalChart
open Filter Set
open scoped ContDiff Topology
open Spectrum
variable {m q n : ℕ}

private def rank (u v : Vec n) := InnerProductSpace.rankOne ℝ u v
private def complement (u : Vec n) := ContinuousLinearMap.id ℝ (Vec n) - rank u u
private def frame (e u : Vec n) : Vec n →L[ℝ] Vec n :=
  rank u e + (complement u).comp (complement e)

private theorem unit_inner (e : Vec n) (ue : ‖e‖=1) : inner ℝ e e = 1 := by
  rw [real_inner_self_eq_norm_sq,ue]; norm_num

private theorem perp_apply (e w : Vec n) : complement e w = w-inner ℝ e w • e := rfl
private theorem perp_orth (e w : Vec n) (ue : ‖e‖=1) : inner ℝ e (complement e w) = 0 := by
  rw [perp_apply,inner_sub_right,real_inner_smul_right,unit_inner _ ue,mul_one,sub_self]

private theorem frame_apply (e u w : Vec n) : frame e u w =
    inner ℝ e w • u + complement u (complement e w) := rfl

private theorem frame_base (e : Vec n) (ue : ‖e‖=1) : frame e e = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro w
  rw [frame_apply,perp_apply e (complement e w),perp_orth e w ue,zero_smul,sub_zero,perp_apply]
  change _ = w
  abel

private theorem maps_top (e u : Vec n) (ue : ‖e‖=1) : frame e u e = u := by
  rw [frame_apply,perp_apply e e,unit_inner _ ue,one_smul,one_smul,sub_self,map_zero,add_zero]

private theorem maps_perp (e u w : Vec n) (uu : ‖u‖=1) :
    inner ℝ u (frame e u w) = inner ℝ e w := by
  rw [frame_apply,inner_add_right,real_inner_smul_right,unit_inner _ uu,mul_one,perp_orth _ _ uu,add_zero]

private theorem smooth_frame (e : Vec n) : ContDiff ℝ ∞ (frame e) := by
  let R : Vec n →L[ℝ] Vec n →L[ℝ] Vec n →L[ℝ] Vec n := InnerProductSpace.rankOne ℝ
  have sm : ContDiff ℝ ∞ (fun w : Vec n => rank w w) := R.contDiff.clm_apply contDiff_id
  have re : ContDiff ℝ ∞ (fun w : Vec n => rank w e) := R.contDiff.clm_apply contDiff_const
  have cp : ContDiff ℝ ∞ (complement (n:=n)) :=
    (contDiff_const (c:=ContinuousLinearMap.id ℝ (Vec n))).sub sm
  have cm : ContDiff ℝ ∞ (fun w : Vec n => (complement w).comp (complement e)) :=
    cp.clm_comp (contDiff_const (c:=complement e))
  exact re.add cm

/-- The input and output operators are evaluated in the input and output
fibres, respectively, including the slow-variable change made by actual GD. -/
def physical (D : Data m q) (A : Vec m → Vec (q+1) →L[ℝ] Vec (q+1)) (p : ℝ × Pt m q) :=
  gd D p.1 (p.2.1,A p.2.1 p.2.2)

def chartGD (D : Data m q) (A : Vec m → Vec (q+1) →L[ℝ] Vec (q+1)) (p : ℝ × Pt m q) : Pt m q :=
  let out := physical D A p
  (out.1,(A out.1).inverse out.2)

theorem local_chart (D : Data m q) (y₀ : Vec m) (h₀ : y₀ ∈ D.openSet) :
    ∃ (U : Set (Vec m)) (u : Vec m → Vec (q+1)) (A : Vec m → Vec (q+1) →L[ℝ] Vec (q+1)),
      IsOpen U ∧ y₀ ∈ U ∧ U ⊆ D.openSet ∧ ContDiffOn ℝ ∞ u U ∧ ContDiffOn ℝ ∞ A U ∧
        A y₀ = ContinuousLinearMap.id ℝ _ ∧
        (∀ y ∈ U, (A y).IsInvertible ∧ A y (D.v y₀) = u y ∧
          (D.v y = u y ∨ D.v y = -u y) ∧
          ∀ w, inner ℝ (u y) (A y w) = inner ℝ (D.v y₀) w) ∧
        ∀ p : ℝ × Pt m q, p.2.1 ∈ U → (physical D A p).1 ∈ U →
          ContDiffAt ℝ ∞ (chartGD D A) p ∧
          ((chartGD D A p).1,A (chartGD D A p).1 (chartGD D A p).2) = physical D A p := by
  obtain ⟨O,u,op,inside,subO,sm,base,line⟩ := local_unit_eigenvector D y₀ h₀
  let e := D.v y₀
  let A (y : Vec m) := frame e (u y)
  have ue : ‖e‖=1 := D.unit y₀ h₀
  have sa : ContDiffOn ℝ ∞ A O := (smooth_frame e).comp_contDiffOn sm
  have ab : A y₀ = ContinuousLinearMap.id ℝ _ := by unfold A; rw [base,frame_base _ ue]
  have ib : (A y₀).IsInvertible := by rw [ab]; exact ContinuousLinearMap.isInvertible_equiv (f:=ContinuousLinearEquiv.refl ℝ _)
  have near : ∀ᶠ y in 𝓝 y₀, y ∈ O ∧ (A y).IsInvertible :=
    (show ∀ᶠ y in 𝓝 y₀, y ∈ O from op.mem_nhds inside).and
    (((sa y₀ inside).contDiffAt (op.mem_nhds inside)).continuousAt.tendsto.eventually ib.eventually_nhds)
  obtain ⟨U,subU,uo,uin⟩ := mem_nhds_iff.mp near
  have subset : U ⊆ O := fun y hy => (subU hy).1
  refine ⟨U,u,A,uo,uin,subset.trans subO,sm.mono subset,sa.mono subset,ab,?_,?_⟩
  · intro y hy
    exact ⟨(subU hy).2,maps_top e (u y) ue,(line y (subset hy)).2.2,
      fun w => maps_perp e (u y) w (line y (subset hy)).1⟩
  · intro p ip out
    have saIn := (sa p.2.1 (subset ip)).contDiffAt (op.mem_nhds (subset ip))
    have sAi : ContDiffAt ℝ ∞ (fun z : ℝ × Pt m q => A z.2.1) p :=
      saIn.comp (f:=fun z : ℝ × Pt m q => z.2.1) p contDiffAt_snd.fst
    let loc (z : ℝ × Pt m q) : ℝ × Pt m q := (z.1,z.2.1,A z.2.1 z.2.2)
    have sl : ContDiffAt ℝ ∞ loc p := contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (sAi.clm_apply contDiffAt_snd.snd))
    have sf : ContDiffAt ℝ ∞ (physical D A) p := (ScalarGraph.gd_smooth D).contDiffAt.comp (f:=loc) p sl
    let slow (z : ℝ × Pt m q) := (physical D A z).1
    have saOut := (sa (slow p) (subset out)).contDiffAt (op.mem_nhds (subset out))
    have inv := (subU out).2
    have si := inv.contDiffAt_map_inverse (𝕜:=ℝ) (n:=∞)
    have sq : ContDiffAt ℝ ∞ (fun z => A (slow z)) p := saOut.comp (f:=slow) p sf.fst
    refine ⟨sf.fst.prodMk ((si.comp (f:=fun z => A (slow z)) p sq).clm_apply sf.snd),?_⟩
    change ((physical D A p).1,A (slow p) ((A (slow p)).inverse (physical D A p).2)) = physical D A p
    rw [inv.self_apply_inverse]

#print axioms local_chart

end EoS.R5.Flat.LocalChart

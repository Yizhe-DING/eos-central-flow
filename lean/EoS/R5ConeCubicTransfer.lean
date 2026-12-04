module
public import EoS.R4ActionTaylor

/- Goal: transfer the scalar action pair law through a cubic state defect.
   Progress: a compact-domain bound for smooth observables. Next: use the
   explicit paired displacement of the prepared, stable polynomial orbit. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeAction
open Set R4.Action
open scoped ContDiff

variable {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- On a compact set of initial parameters, evaluating a smooth observable
    at a perturbed state g+t³e changes its value by O(t³), uniformly for
    small nonnegative t. Smoothness is needed only on the observable's
    open domain and its inputs at t=0 need not be distinct. -/
theorem cubic_transfer {S : Set P} {U : Set (ℝ × X)} (hS : IsCompact S) (hU : IsOpen U)
    {f : ℝ × X → ℝ} (hf : ContDiffOn ℝ ∞ f U) {g e : ℝ × P → X}
    (hg : ContDiff ℝ ∞ g) (he : ContDiff ℝ ∞ e)
    (hz : ∀ p ∈ S, (0,g (0,p)) ∈ U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t p, 0 ≤ t → t ≤ 1/C → p ∈ S →
      (t,g (t,p)+t^3 • e (t,p)) ∈ U ∧
      |f (t,g (t,p)+t^3 • e (t,p))-f (t,g (t,p))| ≤ C*t^3 := by
  let dom : Set (ℝ × P) := {y | (y.1,g y) ∈ U}
  have op : IsOpen dom := hU.preimage (continuous_fst.prodMk hg.continuous)
  obtain ⟨B,hB,base⟩ := compact_flat (g:=fun _ => 0) op hS hz contDiffOn_const 0 (by omega)
  have hBp : 0 < B := by linarith
  let T := 1/B
  let K : Set (ℝ × P) := Icc 0 T ×ˢ S
  let arg (z : ℝ × (ℝ × P)) : ℝ × X := (z.2.1,g z.2+z.1 • e z.2)
  let original (z : ℝ × (ℝ × P)) : ℝ × X := (z.2.1,g z.2)
  let V := (arg ⁻¹' U) ∩ (original ⁻¹' U)
  have sa : ContDiff ℝ ∞ arg := by
    change ContDiff ℝ ∞ (fun z : ℝ × (ℝ × P) => (z.2.1,g z.2+z.1 • e z.2))
    fun_prop
  have so : ContDiff ℝ ∞ original := contDiff_snd.fst.prodMk (hg.comp contDiff_snd)
  have ov : IsOpen V := (hU.preimage sa.continuous).inter (hU.preimage so.continuous)
  have zero_mem (y : ℝ × P) (hy : y ∈ K) : (0,y) ∈ V := by
    have mem := (base y.1 y.2 hy.1.1 hy.1.2 hy.2).1
    change (y.1,g y) ∈ U at mem
    exact ⟨by simpa [arg] using mem,mem⟩
  let diff (z : ℝ × (ℝ × P)) := f (arg z)-f (original z)
  have ma : MapsTo arg V U := fun _ hz => hz.1
  have mo : MapsTo original V U := fun _ hz => hz.2
  have smooth : ContDiffOn ℝ ∞ diff V :=
    (hf.comp sa.contDiffOn ma).sub (hf.comp so.contDiffOn mo)
  obtain ⟨L,hL,law⟩ := compact_flat ov (isCompact_Icc.prod hS) zero_mem smooth 1 (by
    intro p hp j hj
    have : j = 0 := by omega
    subst j
    simp [timeJet,diff,arg,original])
  let C := max B L
  have bl : B ≤ C := le_max_left ..
  have ll : L ≤ C := le_max_right ..
  have hC : 1 ≤ C := hB.trans bl
  refine ⟨C,hC,?_⟩
  intro t p ht htC hp
  have tt : t ≤ T := htC.trans (one_div_le_one_div_of_le hBp bl)
  have t1 : t ≤ 1 := htC.trans ((div_le_iff₀ (by linarith : 0 < C)).mpr (by simpa using hC))
  have t3 : t^3 ≤ t := by simpa using pow_le_pow_of_le_one ht t1 (show 1 ≤ 3 by decide)
  have hm := law (t^3) (t,p) (pow_nonneg ht _) (t3.trans (htC.trans
    (one_div_le_one_div_of_le (by linarith) ll))) ⟨⟨ht,tt⟩,hp⟩
  have h := hm.2.trans (mul_le_mul_of_nonneg_right ll (pow_nonneg (pow_nonneg ht 3) 1))
  exact ⟨hm.1.1,by simpa only [pow_one] using h⟩

#print axioms cubic_transfer
end EoS.R5.ConeAction

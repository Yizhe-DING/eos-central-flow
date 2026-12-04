module
public import EoS.R5ConeCompact
public import EoS.R5ConeStable
public import EoS.R5ConeMetricStep

/- Target: invariance for the actual cone map, both admissibility tests.
   Progress: prove finite-prefix bootstrap and discharge its exit assumptions
   using bounded tracking. Next: prove bounded tracking via the action. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone
open Flat (Vec Pt)
open Set Metric
variable {m q : ℕ}

theorem actual_stable_prefix {mode : FiberBound} (D : Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A B : ℝ} (hA : 0 ≤ A) :
    ∃ H μ : ℝ, B ≤ H ∧ 0 < H ∧ 0 < μ ∧ ∀ δ (p : Pt m q) n, 0 ≤ δ → δ ≤ μ →
      ‖Flat.perp D.flat p.1 p.2‖ ≤ B*δ^2 →
      (∀ j < n, let z := (step D (δ^2))^[j] p
        z.1 ∈ S ∧ ‖z.2‖ ≤ A*δ) →
      let z := (step D (δ^2))^[n] p
      ‖Flat.perp D.flat z.1 z.2‖ ≤ H*δ^2 := by
  obtain ⟨H,μ,BH,hH,hμ,bootstrap⟩ := Stable.stable_prefix D.flat hs sub (B:=B) hA
  obtain ⟨C,c,hC,hc,rem⟩ := compact_scaled_bounds D adm hs sub hH.le hA
  obtain ⟨J,b,hJ,hb,mdiff⟩ := Stable.metric_difference D hs sub hA H
  let L := 1+C+J
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨H,min μ (min c (min b (min 1 (1/L)))),BH,hH,by positivity,?_⟩
  intro δ p n hp hsmall entry path
  obtain ⟨dμ,dc,db,d1,dL⟩ := le_min_iff.mp hsmall |>.imp_right le_min_iff.mp |>.imp_right
    (And.imp_right le_min_iff.mp) |>.imp_right (And.imp_right (And.imp_right le_min_iff.mp))
  have small := (le_div_iff₀ hL).mp dL
  let z (j : ℕ) := (step D (δ^2))^[j] p
  apply bootstrap δ z n hp dμ entry path
  intro j hj cone
  have next : z (j+1) = step D (δ^2) (z j) := Function.iterate_succ_apply' ..
  rw [next]
  obtain ⟨mem,hx⟩ := path j hj
  obtain ⟨ry,rx⟩ := rem δ (z j).1 (z j).2 hp dc mem hx cone
  obtain ⟨md,eq⟩ := mdiff δ (z j).1 (z j).2 hp db mem hx cone
  let raw := Flat.gd D.flat (δ^2) (z j)
  let ref := Robust.step (reference D) (δ^2) (z j)
  let ρ := D.remainder (δ^2) (z j)
  have xsmall : C*δ^3 ≤ δ^2 := by
    have ch : C*δ ≤ 1 := by dsimp [L] at small; nlinarith only [small,hp,mul_nonneg hJ.le hp]
    nlinarith only [mul_le_mul_of_nonneg_right ch (sq_nonneg δ)]
  have ysmall : J*δ^2+C*δ^3 ≤ δ := by
    have coeff : (J+C)*δ ≤ 1 := by dsimp [L] at small; nlinarith only [small,hp]
    have d2 : δ^2 ≤ δ := by nlinarith [mul_nonneg hp (sub_nonneg.mpr d1)]
    nlinarith only [mul_le_mul_of_nonneg_right coeff hp,
      mul_le_mul_of_nonneg_right d2 (mul_nonneg hC.le hp)]
  change ‖(ref.1+ρ.1)-raw.1‖ ≤ δ ∧ ‖(ref.2+ρ.2)-raw.2‖ ≤ δ^2
  change ref.2 = raw.2 at eq
  rw [eq,show raw.2+ρ.2-raw.2=ρ.2 by abel,
      show ref.1+ρ.1-raw.1= (ref.1-raw.1)+ρ.1 by abel]
  exact ⟨(norm_add_le _ _).trans ((add_le_add md ry).trans ysmall),rx.trans xsmall⟩

/-- Bounded tracking closes the only remaining exit in the stable bootstrap.
The aperture is fixed independently of the tube radius. This implication
also constructs the full cone for radius r and every k through slow time T. -/
theorem invariance_of_tracking (mode : FiberBound)
    (track : TrackingBoundedStatement (fun D => AdmissibleFor mode D.flat D.remainder)) :
    InvarianceStatement (fun D => AdmissibleFor mode D.flat D.remainder) := by
  intro m q hm D adm T Y hT flow B M hB hM
  let F := Y '' Icc 0 T
  have ycont : ContinuousOn Y (Icc 0 T) := fun t ht => (flow t ht).2.2.2.2.continuousWithinAt
  have hf : IsCompact F := isCompact_Icc.image_of_continuousOn ycont
  have good : F ⊆ D.flat.openSet := by rintro _ ⟨t,ht,rfl⟩; exact (flow t ht).1
  obtain ⟨b,hb,inD⟩ := hf.exists_cthickening_subset_open D.flat.isOpen good
  let S := cthickening b F
  obtain ⟨C,c,hC,hc,law⟩ := track m q hm D adm T Y hT flow B M hB hM
  let A := C*Real.sqrt (1+M)
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨H,μ,BH,hH,hμ,stable⟩ := actual_stable_prefix D adm (hf.cthickening (r:=b)) inD (B:=B) hA.le
  refine ⟨H,BH,?_⟩
  intro r hr
  let ν := min μ (min (b/A) (r/A))
  have hν : 0 < ν := lt_min hμ (lt_min (div_pos hb hA) (div_pos hr hA))
  refine ⟨min c (min r (ν^2)),by positivity,?_⟩
  intro ε E p he hsmall hE hEM entry k hk
  let δ := Real.sqrt ε
  have hp : 0 ≤ δ := Real.sqrt_nonneg _
  have sq : δ^2 = ε := Real.sq_sqrt he.le
  obtain ⟨ec,er,en⟩ := le_min_iff.mp hsmall |>.imp_right le_min_iff.mp
  have dsmall : δ ≤ ν := (Real.sqrt_le_iff).mpr ⟨hν.le,en⟩
  obtain ⟨dμ,db,dr⟩ := le_min_iff.mp dsmall |>.imp_right le_min_iff.mp
  have path (j : ℕ) (hj : (j:ℝ)*ε ≤ T) :
      let z := (step D ε)^[j] p
      z.1 ∈ S ∧ ‖z.2‖ ≤ A*δ := by
    let z := (step D ε)^[j] p
    have est := (law ε E p he ec hE hEM entry j hj).2
    rw [Real.sqrt_mul he.le] at est
    have bd : ‖z.1-Y (j*ε)‖+‖z.2‖ ≤ A*δ := by
      apply est.trans
      dsimp [A,δ]
      calc _ ≤ C*(Real.sqrt ε*Real.sqrt (1+M)) := by gcongr
           _ = _ := by ring
    have mem : Y (j*ε) ∈ F := mem_image_of_mem _ ⟨by positivity,hj⟩
    refine ⟨mem_cthickening_of_dist_le z.1 _ b F mem ?_,by linarith only [bd,norm_nonneg (z.1-Y (j*ε))]⟩
    rw [dist_eq_norm]
    have cutoff := (le_div_iff₀ hA).mp db
    linarith only [bd,norm_nonneg z.2,cutoff,mul_comm A δ]
  have pre (j : ℕ) (hj : j < k) := path j ((mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ k by exact_mod_cast hj.le) he.le).trans hk)
  have slab := stable δ p k hp dμ (sq.symm ▸ entry.2.2.1) (by simpa only [sq] using pre)
  rw [sq] at slab
  obtain ⟨ys,hn⟩ := path k hk
  exact ⟨inD ys,hn.trans (by linarith only [(le_div_iff₀ hA).mp dr,mul_comm A δ]),
    he.le,er,slab.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hH.le)⟩

#print axioms actual_stable_prefix
#print axioms invariance_of_tracking
end EoS.R5.Cone

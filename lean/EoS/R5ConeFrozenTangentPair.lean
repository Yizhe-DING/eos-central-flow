module
public import EoS.R5ConeTangentPairPrefix
public import EoS.R5ConePairIntensity

/- Goal: identify the actual two-step tangent drift and its weak version
in the corrected phase, at one physical footpoint. Progress: control field
motion and the paired raw intensity. Next: use the result for sharpness. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone
open Flat (Vec Pt)
open Set Critical
open scoped ContDiff
variable {m q : ℕ}

private theorem compact_vector {V : Set (Vec m)} (op : IsOpen V) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ V) {f : Vec m → Vec m} (sm : ContDiffOn ℝ ∞ f V) :
    ∃ C : ℝ, 0<C ∧ (∀ y ∈ S, ‖f y‖ ≤ C) ∧ ∀ y ∈ S, ∀ z ∈ S, ‖f z-f y‖ ≤ C*‖z-y‖ := by
  obtain ⟨L,lip⟩ : ∃ L, LipschitzOnWith L f S := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
    intro x hx
    obtain ⟨L,V,hV,v⟩ := ((sm.contDiffAt (op.mem_nhds (sub hx))).of_le
      (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,v⟩
  obtain ⟨J,b⟩ := hs.bddAbove_image ((sm.continuousOn.mono sub).norm)
  let C := max 1 (max (L:ℝ) J)
  refine ⟨C,zero_lt_one.trans_le (le_max_left ..),fun y hy =>
    (b (mem_image_of_mem _ hy)).trans ((le_max_right ..).trans (le_max_right ..)),?_⟩
  intro y hy z hz
  exact (lip.norm_sub_le hz hy).trans (mul_le_mul_of_nonneg_right
    ((le_max_left ..).trans (le_max_right ..)) (norm_nonneg _))

/-- The measured physical phase and sharpness momentum are bounded on an
amplitude/sharpness box, including zero and arbitrary axis signs. -/
theorem phase_box (D : Flat.Data m q) {S : Set (Vec m)} (hs : IsCompact S)
    (sub : S ⊆ D.openSet) {A : ℝ} (hA : 0 ≤ A) :
    ∃ M : ℝ, 0<M ∧ ∀ δ (p : Pt m q), 0<δ → δ≤1 → p.1∈S → ‖p.2‖≤A*δ →
      |D.s p.1-2|≤A*δ → |phaseValue D δ p| ≤ M ∧ |phaseSharp D δ p.1| ≤ A := by
  obtain ⟨F,hF,fields⟩ := signed_field_bounds D hs sub
  let R := A+F
  have r0 : 0<R := by dsimp [R]; linarith
  let C := F/2+3*F*A/4
  have c0 : 0<C := by dsimp [C]; nlinarith only [hF,mul_nonneg (by linarith : 0 ≤ F) hA]
  refine ⟨R+C*R^2,by positivity,?_⟩
  intro δ p hd h1 yy nx sh
  have a : |inner ℝ (D.v p.1) p.2| ≤ A*δ := (abs_real_inner_le_norm ..).trans
    (by simpa [D.unit p.1 (sub yy)] using nx)
  let u := phaseSharp D δ p.1
  have ub : |u| ≤ A := by rw [show u=(D.s p.1-2)/δ from rfl,abs_div,abs_of_pos hd]; exact (div_le_iff₀ hd).mpr sh
  have f := (fields p.1 yy).2
  let x := phaseAmplitude D δ p
  have xb : |x| ≤ R := by
    apply (abs_sub ..).trans
    rw [abs_div,abs_of_pos hd,abs_mul,abs_of_pos hd]
    exact add_le_add ((div_le_iff₀ hd).mpr a) (by simpa using mul_le_mul h1 f.2 (abs_nonneg _) zero_le_one)
  let Q := -3*Flat.phi D p.1
  let c := phaseQuadratic D δ p.1
  have cb : |c| ≤ C := by
    change |-Q/2+δ*(3*Q*u/4)| ≤ C
    apply (abs_add_le ..).trans
    rw [abs_div (-Q) 2,abs_neg,abs_mul δ _,abs_of_pos hd,abs_div (3*Q*u) 4,abs_mul (3*Q) u,abs_mul 3 Q]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by norm_num : (0:ℝ)<4)]
    have fq : |Q| ≤ F := f.1
    have qa := mul_le_mul fq ub (abs_nonneg _) (by linarith : 0 ≤ F)
    dsimp only [C]
    nlinarith only [fq,qa,mul_le_mul_of_nonneg_right h1 (show 0 ≤ |Q| * |u| by positivity)]
  have bx : |x|^2 ≤ R^2 := pow_le_pow_left₀ (abs_nonneg _) xb 2
  refine ⟨(abs_add_le ..).trans ?_,ub⟩
  change |x|+|δ*c*x^2| ≤ _
  rw [abs_mul,abs_mul,abs_of_pos hd,abs_pow]
  exact add_le_add xb (mul_le_mul (by simpa using mul_le_mul h1 cb (abs_nonneg _) zero_le_one)
    bx (sq_nonneg _) c0.le)

/-- Strong expansion of the actual pair at its incoming footpoint.
Deleting the cubic amplitude correction gives the weak drift there. -/
theorem frozen_tangent_pair (D : Cone.Data m q) (adm : SplitAdmissible D.flat D.remainder)
    {S : Set (Vec m)} (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A B : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ δ (p : Pt m q) k, 0<δ → δ≤μ →
      ‖Flat.perp D.flat p.1 p.2‖ ≤ B*δ^2 →
      let z (j : ℕ) := (step D (δ^2))^[j] p
      (∀ j ≤ k+1, (z j).1 ∈ S ∧ ‖(z j).2‖ ≤ A*δ ∧ |D.flat.s (z j).1-2| ≤ A*δ) →
      let y := (z k).1
      let g := Robust.metricGrad D.metric (Flat.hV D.flat) y
      let s := Robust.metricGrad D.metric D.flat.s y
      let X := phaseValue D.flat δ (z k)
      let u := phaseSharp D.flat δ y
      let b := (z (k+2)).1-y
      ‖b+((2*δ^2) • g+(δ^2*(1+δ*u)*X^2) • s)‖ ≤ C*(δ^4+δ^3*(1-D.flat.gap)^k) ∧
      ‖b+((2*δ^2) • g+(δ^2*X^2) • s)‖ ≤ C*δ^3 ∧ ‖b‖ ≤ C*δ^2 := by
  let g := Robust.metricGrad D.metric (Flat.hV D.flat)
  let s := Robust.metricGrad D.metric D.flat.s
  have hv : ContDiff ℝ ∞ (Flat.hV D.flat) := D.flat.smoothH.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨G,hG,gb,gl⟩ := compact_vector D.flat.isOpen hs sub (f:=g)
    (fun y hy => (ConeMetric.smooth_grad D.metric D.flat.isOpen hy hv.contDiffAt).contDiffWithinAt)
  obtain ⟨N,hN,sb,sl⟩ := compact_vector D.flat.isOpen hs sub (f:=s)
    (fun y hy => (ConeMetric.smooth_grad D.metric D.flat.isOpen hy (D.flat.smoothS.contDiffAt
      (D.flat.isOpen.mem_nhds hy))).contDiffWithinAt)
  obtain ⟨H,d,_,_,hd,slab⟩ := actual_stable_prefix D adm hs sub (B:=B) hA
  let R := max A H
  have ar : A ≤ R := le_max_left ..
  obtain ⟨J,c,hJ,hc,move⟩ := Slaving.actual_expansion D adm hs sub (hA.trans ar)
  obtain ⟨L,v,hL,hv',pair⟩ := tangent_pair_prefix D adm hs sub (B:=B) hA
  obtain ⟨I,μ,hI,hμ,intense⟩ := intensity_prefix D adm hs sub (B:=B) hA
  obtain ⟨M,hM,box⟩ := phase_box D.flat hs sub hA
  let F := L+G*J+A^2*N*J/2+I*N/2
  have hF : 0<F := by dsimp [F]; positivity
  let W := 2*F+A*M^2*N
  have hW : 0<W := by dsimp [W]; positivity
  let C := F+W+2*G+M^2*N
  have fc : F ≤ C := by dsimp [C]; nlinarith only [hW,hG,mul_nonneg (sq_nonneg M) hN.le]
  have wc : W ≤ C := by dsimp [C]; nlinarith only [hF,hG,mul_nonneg (sq_nonneg M) hN.le]
  refine ⟨C,min (min d c) (min v (min μ 1)),hF.trans_le fc,by positivity,?_⟩
  intro δ p k dp dt entry z path y gy sy X u b
  obtain ⟨left,right⟩ := le_min_iff.mp dt
  obtain ⟨dd,dc⟩ := le_min_iff.mp left
  obtain ⟨dv,dμ1⟩ := le_min_iff.mp right
  obtain ⟨dμ,d1⟩ := le_min_iff.mp dμ1
  have hk := Nat.le_succ k
  let t := z (k+1)
  have eqn : t=step D (δ^2) (z k) := Function.iterate_succ_apply' ..
  obtain ⟨yy,nx,sharp⟩ := path k hk
  obtain ⟨zz,nn,_⟩ := path (k+1) le_rfl
  have wx := slab δ p k dp.le dd entry (fun i hi => ⟨(path i (hi.le.trans hk)).1,(path i (hi.le.trans hk)).2.1⟩)
  have dy := (move δ y (z k).2 dp dc yy (nx.trans (mul_le_mul_of_nonneg_right ar dp.le))
    (wx.trans (mul_le_mul_of_nonneg_right (show H ≤ R from le_max_right ..) (sq_nonneg δ)))).1
  change ‖(step D (δ^2) (z k)).1-y‖ ≤ _ at dy
  rw [←eqn] at dy
  have eg := (gl y yy t.1 zz).trans (mul_le_mul_of_nonneg_left dy hG.le)
  have es := (sl y yy t.1 zz).trans (mul_le_mul_of_nonneg_left dy hN.le)
  let raw (j : ℕ) := inner ℝ (D.flat.v (z j).1) (z j).2
  have nb : |raw (k+1)| ≤ A*δ := (abs_real_inner_le_norm ..).trans
    (by simpa [D.flat.unit (z (k+1)).1 (sub zz)] using nn)
  have sq : (raw (k+1))^2 ≤ A^2*δ^2 := by simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) nb 2
  let sum := (raw k)^2+(raw (k+1))^2
  let j := δ^2*(1+δ*u)*X^2
  have ai : |sum-2*j| ≤ I*δ^4 := by
    have est := intense δ p k dp dμ entry path
    change |sum-2*δ^2*(1+δ*u)*X^2| ≤ _ at est
    rwa [show 2*j=2*δ^2*(1+δ*u)*X^2 by dsimp [j]; ring]
  let θ := (1-D.flat.gap)^k
  have θ0 : 0 ≤ θ := pow_nonneg (sub_nonneg.mpr D.flat.gap_le_one) _
  have θ1 : θ ≤ 1 := pow_le_one₀ (sub_nonneg.mpr D.flat.gap_le_one) (by linarith [D.flat.gap_pos])
  let err := b+(tangentForce D (δ^2) (z k)+tangentForce D (δ^2) t)
  have en : ‖err‖ ≤ L*(δ^4+δ^3*θ) := pair δ p k dp dv entry path
  let s1 := δ^2 • (g t.1-gy)
  let s2 := ((raw (k+1))^2/2) • (s t.1-sy)
  let s3 := ((sum-2*j)/2) • sy
  have n1 : ‖s1‖ ≤ G*J*δ^4 := by
    rw [show ‖s1‖=δ^2*‖g t.1-gy‖ by simp [s1,norm_smul]]
    nlinarith only [mul_le_mul_of_nonneg_left eg (sq_nonneg δ)]
  have n2 : ‖s2‖ ≤ A^2*N*J/2*δ^4 := by
    rw [show ‖s2‖=((raw (k+1))^2/2)*‖s t.1-sy‖ by simp [s2,norm_smul]]
    nlinarith only [mul_le_mul sq es (norm_nonneg _) (by positivity)]
  have n3 : ‖s3‖ ≤ I*N/2*δ^4 := by
    dsimp [s3]
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith only [mul_le_mul ai (sb y yy) (norm_nonneg _) (by positivity)]
  let strong := b+((2*δ^2) • gy+j • sy)
  have rep : strong = err-s1-s2-s3 := by
    change _ = (b+((δ^2 • gy+((raw k)^2/2) • sy)+(δ^2 • g t.1+((raw (k+1))^2/2) • s t.1)))-s1-s2-s3
    dsimp only [s1,s2,s3,strong,sum]
    module
  have st : ‖strong‖ ≤ F*(δ^4+δ^3*θ) := by
    rw [rep]
    apply (norm_sub_le ..).trans
    apply (add_le_add (norm_sub_le ..) n3).trans
    apply (add_le_add (add_le_add (norm_sub_le ..) n2) le_rfl).trans
    dsimp [F]
    nlinarith only [en,n1,mul_nonneg (show 0 ≤ G*J+A^2*N*J/2+I*N/2 by positivity)
      (mul_nonneg (pow_nonneg dp.le 3) θ0)]
  refine ⟨st.trans (mul_le_mul_of_nonneg_right fc (by positivity)),?_⟩
  obtain ⟨xb,ub⟩ := box δ (z k) dp d1 yy nx sharp
  have xb2 : X^2 ≤ M^2 := by simpa [X] using pow_le_pow_left₀ (abs_nonneg _) xb 2
  let weak := b+((2*δ^2) • gy+(δ^2*X^2) • sy)
  have diff : weak = strong-(δ^3*u*X^2) • sy := by dsimp [weak,strong,j]; module
  have dif := mul_le_mul (mul_le_mul ub xb2 (sq_nonneg _) hA) (sb y yy) (norm_nonneg _) (by positivity)
  have weakb : ‖weak‖ ≤ W*δ^3 := by
    rw [diff]
    apply (norm_sub_le ..).trans
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg X),
      abs_of_nonneg (pow_nonneg dp.le 3)]
    dsimp only [W]
    nlinarith only [st,mul_le_mul_of_nonneg_right d1 (show 0 ≤ F*δ^3 by positivity),
      mul_le_mul_of_nonneg_right θ1 (show 0 ≤ F*δ^3 by positivity),mul_le_mul_of_nonneg_left dif (pow_nonneg dp.le 3)]
  refine ⟨weakb.trans (mul_le_mul_of_nonneg_right wc (pow_nonneg dp.le _)),?_⟩
  have bRep : b=weak-((2*δ^2) • gy+(δ^2*X^2) • sy) := by dsimp [weak]; abel
  rw [bRep]
  apply (norm_sub_le ..).trans
  apply (add_le_add weakb (norm_add_le ..)).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*δ^2),
    abs_of_nonneg (by positivity : 0 ≤ δ^2*X^2)]
  dsimp only [C]
  nlinarith only [mul_le_mul_of_nonneg_right d1 (show 0 ≤ W*δ^2 by positivity),
    mul_le_mul_of_nonneg_left (gb y yy) (sq_nonneg δ),mul_le_mul_of_nonneg_left
    (mul_le_mul xb2 (sb y yy) (norm_nonneg _) (sq_nonneg M)) (sq_nonneg δ),mul_nonneg hF.le (sq_nonneg δ)]

#print axioms phase_box
#print axioms frozen_tangent_pair
end EoS.R5.Cone

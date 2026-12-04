module

public import EoS.R5RobustStatement
public import EoS.R5FlatSharpIncrement
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/- Target: derive the position and sharpness increments for the actual robust
   step, uniformly on arbitrary compact subsets of the metric chart. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Robust
open Flat (Vec Pt)
open Set
open scoped ContDiff
variable {m q : ℕ}

private theorem split_norm {Z : Type*} [NormedAddCommGroup Z] (u v : Z) :
    ‖u‖ ≤ ‖u-v‖+‖v‖ := by
  simpa only [sub_add_cancel] using norm_add_le (u-v) v

/-- The local factorization gives a uniform cubic tangent error on each compact
base set, including when the particular coefficient varies between charts. -/
theorem compact_tangent_remainder (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K)
    (sub : K ⊆ D.flat.openSet) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ y ξ, 0 ≤ δ → δ ≤ μ → y ∈ K →
      ‖ξ‖ ≤ B*δ → ‖(D.remainder (δ^2) (y,ξ)).1‖ ≤ C*δ^3 := by
  let P (U : Set (Vec m)) := ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ y ξ,
    0 ≤ δ → δ ≤ μ → y ∈ U → ‖ξ‖ ≤ B*δ → ‖(D.remainder (δ^2) (y,ξ)).1‖ ≤ C*δ^3
  change P K
  refine hk.induction_on (p:=P) ?_ ?_ ?_ ?_
  · exact ⟨1,1,one_pos,one_pos,fun _ _ _ _ _ h => False.elim h⟩
  · rintro U V incl ⟨C,r,hC,hr,H⟩
    exact ⟨C,r,hC,hr,fun δ y ξ hd hs hy => H δ y ξ hd hs (incl hy)⟩
  · rintro U V ⟨C,r,hC,hr,H⟩ ⟨J,s,hJ,hs,G⟩
    refine ⟨max C J,min r s,hC.trans_le (le_max_left ..),lt_min hr hs,?_⟩
    intro δ y ξ hd hμ hy hn
    rcases hy with hy|hy
    · exact (H δ y ξ hd ((le_min_iff.mp hμ).1) hy hn).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg hd _))
    · exact (G δ y ξ hd ((le_min_iff.mp hμ).2) hy hn).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hd _))
  · intro y hy
    obtain ⟨U,op,mem,subU,r,C,hr,hC,A,_,law⟩ := D.admissible y (sub hy)
    let L := 1+B^2
    have hL : 0 < L := by dsimp [L]; positivity
    let μ := min 1 (r/(1+B))
    have pμ : 0 < μ := lt_min one_pos (div_pos hr (by linarith))
    refine ⟨U,mem_nhdsWithin_of_mem_nhds (op.mem_nhds mem),C*(L^2+L*B),μ,by positivity,pμ,?_⟩
    intro δ z ξ hd hμ hz hn
    have h1 := (le_min_iff.mp hμ).1
    have hrδ := (le_div_iff₀ (by linarith : 0 < 1+B)).mp (le_min_iff.mp hμ).2
    have d2 : δ^2 ≤ δ := by nlinarith [mul_nonneg hd (sub_nonneg.mpr h1)]
    have d4 : (δ^2)^2 ≤ δ^3 := by nlinarith [mul_nonneg (pow_nonneg hd 3) (sub_nonneg.mpr h1)]
    let l := δ^2+‖ξ‖^2
    have hl : 0 ≤ l := by dsimp [l]; positivity
    have scale : l ≤ L*δ^2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hn 2
      dsimp [l,L]
      nlinarith only [h]
    obtain ⟨coeff,err,_⟩ := law z hz ξ (by linarith only [hn,hrδ,hd]) (δ^2) (sq_nonneg _)
      (by linarith only [d2,hrδ,mul_nonneg hB hd])
    let v := D.flat.v z
    let p : Pt m q := (z,ξ)
    let proj := inner ℝ v ξ • v
    have hv : ‖v‖ = 1 := D.flat.unit z (subU hz)
    have hpr : ‖proj‖ ≤ B*δ := by
      have hx := abs_real_inner_le_norm v ξ
      rw [hv,one_mul] at hx
      simpa only [proj,norm_smul,Real.norm_eq_abs,hv,mul_one] using hx.trans hn
    have summed := split_norm ((D.remainder (δ^2) p).1) (A (p,δ^2) proj)
    calc
      _ ≤ C*l^2 + ‖A (p,δ^2)‖*‖proj‖ :=
        summed.trans (add_le_add err (ContinuousLinearMap.le_opNorm _ _))
      _ ≤ C*(L*δ^2)^2 + (C*(L*δ^2))*(B*δ) :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl scale 2) hC.le)
          (mul_le_mul (coeff.trans (mul_le_mul_of_nonneg_left scale hC.le)) hpr
            (norm_nonneg _) (by positivity))
      _ ≤ C*(L^2+L*B)*δ^3 := by
        nlinarith only [mul_le_mul_of_nonneg_left d4 (by positivity : 0 ≤ C*L^2)]

private theorem inverse_smooth (D : Data m q) : ContDiffOn ℝ ∞
    (fun y => (D.metric.gram y).symm.toContinuousLinearMap) D.flat.openSet := by
  intro y hy
  have inv := ContinuousLinearMap.isInvertible_equiv (f:=D.metric.gram y)
  have eqn : (fun y => (D.metric.gram y).symm.toContinuousLinearMap) =
      fun y => (D.metric.gram y).toContinuousLinearMap.inverse :=
    funext (fun z => (ContinuousLinearMap.inverse_equiv _).symm)
  rw [eqn]
  exact (inv.contDiffAt_map_inverse (𝕜:=ℝ) (n:=∞)).comp_contDiffWithinAt y (D.metric.smooth y hy)

/-- The robust tangent increment on the scaled normal tube. The error constant
   controls every allowed normal remainder and every stable direction. -/
theorem tangent_step (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K)
    (sub : K ⊆ D.flat.openSet) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C μ : ℝ, 1 ≤ C ∧ 0 < μ ∧ ∀ δ y a w, 0 ≤ δ → δ ≤ μ → y ∈ K → |a| ≤ B → ‖w‖ ≤ B →
      let ξ := δ • (a • D.flat.v y) + δ^2 • w
      ‖((step D (δ^2) (y,ξ)).1-y) + δ^2 •
        (metricGrad D.metric (Flat.hV D.flat) y + (a^2/2) • metricGrad D.metric D.flat.s y)‖
          ≤ C*δ^3 := by
  obtain ⟨A,hA,flat⟩ := Flat.SharpStep.tangent_step D.flat hk sub B
  obtain ⟨E,μ,hE,hμ,err⟩ := compact_tangent_remainder D hk sub (B:=2*B) (by linarith)
  obtain ⟨N,hn⟩ := hk.bddAbove_image (((inverse_smooth D).continuousOn.mono sub).norm)
  let C := max 1 (N*A+E)
  refine ⟨C,min 1 (min (1/A) μ),le_max_left ..,by positivity,?_⟩
  intro δ y a w hd hsmall hy ha hw
  obtain ⟨h1,hs,hμδ⟩ := le_min_iff.mp hsmall |>.imp_right le_min_iff.mp
  let ξ := δ • (a • D.flat.v y) + δ^2 • w
  have d2 : δ^2 ≤ δ := by nlinarith [mul_nonneg hd (sub_nonneg.mpr h1)]
  have nx : ‖ξ‖ ≤ 2*B*δ := by
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd,abs_of_nonneg (sq_nonneg δ),
      D.flat.unit y (sub hy),mul_one]
    nlinarith only [mul_le_mul_of_nonneg_left ha hd,mul_le_mul_of_nonneg_left hw (sq_nonneg δ),
      mul_le_mul_of_nonneg_right d2 hB]
  let J := (D.metric.gram y).symm.toContinuousLinearMap
  let F := Flat.grad (Flat.hV D.flat) y + (a^2/2) • Flat.grad D.flat.s y
  let X := ((Flat.gd D.flat (δ^2) (y,ξ)).1-y) + δ^2 • F
  have hX : ‖X‖ ≤ A*δ^3 := flat δ y a w hd hs hy ha hw
  have hJ : ‖J‖ ≤ N := hn (mem_image_of_mem _ hy)
  have ident : ((step D (δ^2) (y,ξ)).1-y) + δ^2 •
      (metricGrad D.metric (Flat.hV D.flat) y + (a^2/2) • metricGrad D.metric D.flat.s y)
      = J X + (D.remainder (δ^2) (y,ξ)).1 := by
    simp [J,X,F,step,Flat.gd,metricGrad,map_smul]
    abel
  dsimp only
  rw [ident]
  apply (norm_add_le _ _).trans
  calc
    ‖J X‖ + ‖(D.remainder (δ^2) (y,ξ)).1‖ ≤ N*(A*δ^3)+E*δ^3 :=
      add_le_add ((J.le_opNorm X).trans (mul_le_mul hJ hX (norm_nonneg _)
        ((norm_nonneg _).trans hJ))) (err δ y ξ hd hμδ hy nx)
    _ ≤ C*δ^3 := by
      nlinarith only [mul_le_mul_of_nonneg_right (le_max_right 1 (N*A+E)) (pow_nonneg hd 3)]

private theorem pairing_derivative (D : Data m q) {y : Vec m} (hy : y ∈ D.flat.openSet)
    (f : Vec m → ℝ) (v : Vec m) :
    pairing D.metric y (metricGrad D.metric f y) v = fderiv ℝ f y v := by
  rw [← Flat.grad_pairing, pairing, D.metric.symm y hy]
  simp [metricGrad]

private theorem slope_sq (D : Data m q) {y : Vec m} (hy : y ∈ D.flat.openSet) :
    (slope D y)^2 = pairing D.metric y (metricGrad D.metric D.flat.s y)
      (metricGrad D.metric D.flat.s y) := by
  apply Real.sq_sqrt
  by_cases hv : metricGrad D.metric D.flat.s y = 0
  · simp [hv,pairing]
  · exact (D.metric.pos y hy _ hv).le

private theorem metricGrad_continuousOn (D : Data m q) (f : Vec m → ℝ)
    (hf : ContDiffOn ℝ ∞ f D.flat.openSet) : ContinuousOn (metricGrad D.metric f) D.flat.openSet :=
  (inverse_smooth D).continuousOn.clm_apply (Flat.SharpStep.grad_continuousOn D.flat.isOpen hf)

/-- The squared metric slope is the coefficient of the fast-mode feedback in
the robust P-map. Localization and the estimate hold for its actual output. -/
theorem sharp_increment (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K)
    (sub : K ⊆ D.flat.openSet) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C μ : ℝ, 1 ≤ C ∧ 0 < μ ∧ ∀ δ y a w, 0 ≤ δ → δ ≤ μ → y ∈ K → |a| ≤ B → ‖w‖ ≤ B →
      let ξ := δ • (a • D.flat.v y) + δ^2 • w
      let z := (step D (δ^2) (y,ξ)).1
      z ∈ D.flat.openSet ∧ |D.flat.s z-D.flat.s y-δ^2*b D y+(δ*a)^2*(slope D y)^2/2| ≤ C*δ^3 := by
  obtain ⟨A,μ,hA,hμ,hstep⟩ := tangent_step D hk sub hB
  have sh : ContDiff ℝ ∞ (Flat.hV D.flat) := D.flat.smoothH.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨M1,h1⟩ := hk.bddAbove_image (((metricGrad_continuousOn D _ D.flat.smoothS).mono sub).norm)
  obtain ⟨M2,h2⟩ := hk.bddAbove_image (((metricGrad_continuousOn D _ sh.contDiffOn).mono sub).norm)
  obtain ⟨M0,h0⟩ := hk.bddAbove_image (((Flat.SharpStep.grad_continuousOn
    D.flat.isOpen D.flat.smoothS).mono sub).norm)
  let M := max (max 1 M0) (max M1 M2)
  have hM : 1 ≤ M := (le_max_left ..).trans (le_max_left ..)
  let V := M + B^2/2*M
  let P := V+A
  obtain ⟨J,hJ,hobs⟩ := Flat.SharpStep.observable_taylor D.flat hk sub P
  let C := max (max A J) (J+M*A)
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hJC : J ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCC : J+M*A ≤ C := le_max_right _ _
  refine ⟨C,min 1 (min μ (1/J)),hA.trans hAC,by positivity,?_⟩
  intro δ y a w hδ ht hy ha hw
  let z := (step D (δ^2) (y,δ • (a • D.flat.v y) + δ^2 • w)).1
  let dy := z-y
  let F := metricGrad D.metric (Flat.hV D.flat) y + (a^2/2) • metricGrad D.metric D.flat.s y
  change z ∈ D.flat.openSet ∧ |D.flat.s z-D.flat.s y-δ^2*b D y+(δ*a)^2*(slope D y)^2/2| ≤ C*δ^3
  obtain ⟨d1,smallA,smallJ⟩ := le_min_iff.mp ht |>.imp_right le_min_iff.mp
  have d2 : δ^2 ≤ δ := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr d1)]
  have d3 : δ^3 ≤ δ^2 := by nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr d1)]
  have d4 : (δ^2)^2 ≤ δ^3 := by nlinarith [mul_nonneg (pow_nonneg hδ 3) (sub_nonneg.mpr d1)]
  have herr : ‖dy+δ^2 • F‖ ≤ A*δ^3 := hstep δ y a w hδ smallA hy ha hw
  have gs : ‖metricGrad D.metric D.flat.s y‖ ≤ M :=
    (h1 (mem_image_of_mem _ hy)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have gh : ‖metricGrad D.metric (Flat.hV D.flat) y‖ ≤ M :=
    (h2 (mem_image_of_mem _ hy)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ge : ‖Flat.grad D.flat.s y‖ ≤ M :=
    (h0 (mem_image_of_mem _ hy)).trans ((le_max_right _ _).trans (le_max_left _ _))
  have Fbound : ‖F‖ ≤ V := by
    refine (norm_add_le _ _).trans (add_le_add gh ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have a2 : a^2 ≤ B^2 := (sq_abs a).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ha 2)
    exact mul_le_mul (by linarith) gs (norm_nonneg _) (by positivity)
  have disp : ‖dy‖ ≤ δ^2*P := by
    calc
      ‖dy‖ = ‖(dy+δ^2 • F)-δ^2 • F‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖dy+δ^2 • F‖ + ‖δ^2 • F‖ := norm_sub_le _ _
      _ ≤ A*δ^3 + δ^2*V := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact add_le_add herr (mul_le_mul_of_nonneg_left Fbound (sq_nonneg _))
      _ ≤ δ^2*P := by dsimp [P]; nlinarith [mul_le_mul_of_nonneg_left d3 (by linarith : 0 ≤ A)]
  by_cases zero : δ = 0
  · subst δ
    have d0 : dy = 0 := norm_le_zero_iff.mp (by simpa using disp)
    have zy : z = y := sub_eq_zero.mp d0
    simpa [zy] using sub hy
  have pos : 0 < δ^2 := sq_pos_of_ne_zero zero
  let v := (δ^2)⁻¹ • dy
  have vbound : ‖v‖ ≤ P := by
    rw [show ‖v‖ = ‖dy‖/δ^2 by
      simp [v,norm_smul,Real.norm_eq_abs,div_eq_inv_mul]]
    apply (div_le_iff₀ pos).mpr
    simpa only [mul_comm P (δ^2)] using disp
  have scale : δ^2 • v = dy := by simp [v,smul_smul,pos.ne']
  have zy : y+δ^2 • v = z := by rw [scale]; dsimp [dy]; abel
  obtain ⟨dom,R⟩ := hobs (δ^2) y v pos.le (d2.trans smallJ) hy vbound
  rw [zy] at dom R
  refine ⟨dom,?_⟩
  have linear : δ^2 * fderiv ℝ D.flat.s y v = fderiv ℝ D.flat.s y dy := by
    calc
      _ = fderiv ℝ D.flat.s y (δ^2 • v) := ((fderiv ℝ D.flat.s y).map_smul (δ^2) v).symm
      _ = _ := congrArg (fderiv ℝ D.flat.s y) scale
  rw [linear] at R
  have fval : fderiv ℝ D.flat.s y F = -(b D y)+(a^2/2)*(slope D y)^2 := by
    rw [show F = _ from rfl, map_add, map_smul, smul_eq_mul,
      ← pairing_derivative D (sub hy), ← pairing_derivative D (sub hy), slope_sq D (sub hy)]
    simp [b]
  have graderr : |fderiv ℝ D.flat.s y (dy+δ^2 • F)| ≤ M*(A*δ^3) := by
    rw [← Flat.grad_pairing]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ge herr (norm_nonneg _) (by linarith))
  change |D.flat.s z-D.flat.s y-δ^2*b D y+(δ*a)^2*(slope D y)^2/2| ≤ _
  calc
    _ = |(D.flat.s z-D.flat.s y-fderiv ℝ D.flat.s y dy)+fderiv ℝ D.flat.s y (dy+δ^2 • F)| := by
      rw [map_add,map_smul,smul_eq_mul,fval]; congr 1; ring
    _ ≤ |D.flat.s z-D.flat.s y-fderiv ℝ D.flat.s y dy|+|fderiv ℝ D.flat.s y (dy+δ^2 • F)| := abs_add_le _ _
    _ ≤ J*(δ^2)^2+M*(A*δ^3) := add_le_add R graderr
    _ ≤ C*δ^3 := by
      nlinarith [mul_le_mul_of_nonneg_left d4 (by linarith : 0 ≤ J),
        mul_le_mul_of_nonneg_right hCC (pow_nonneg hδ 3)]

#print axioms tangent_step
#print axioms sharp_increment
end EoS.R5.Robust

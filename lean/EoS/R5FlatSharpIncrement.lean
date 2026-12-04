module
public import EoS.R5FlatSharpTaylor
public import EoS.R4ActionTaylor

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.SharpStep
open Set Filter EoS.R4.Action
open scoped ContDiff Topology
variable {m q : ℕ}

theorem observable_taylor (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K)
    (hopen : K ⊆ D.openSet) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t y v, 0 ≤ t → t ≤ 1/C → y ∈ K → ‖v‖ ≤ B →
      y+t • v ∈ D.openSet ∧ |D.s (y+t • v)-D.s y-t*fderiv ℝ D.s y v| ≤ C*t^2 := by
  let base (z : ℝ × (Vec m × Vec m)) := z.2.1
  let shifted (z : ℝ × (Vec m × Vec m)) := z.2.1+z.1 • z.2.2
  let U := (base ⁻¹' D.openSet) ∩ (shifted ⁻¹' D.openSet)
  let r (z : ℝ × (Vec m × Vec m)) :=
    D.s (shifted z)-D.s (base z)-z.1*fderiv ℝ D.s (base z) z.2.2
  have sm0 : ContDiff ℝ ∞ base := contDiff_snd.fst
  have sm1 : ContDiff ℝ ∞ shifted := by unfold shifted; fun_prop
  have Uo : IsOpen U := (D.isOpen.preimage sm0.continuous).inter (D.isOpen.preimage sm1.continuous)
  have m0 : MapsTo base U D.openSet := fun _ hz => hz.1
  have m1 : MapsTo shifted U D.openSet := fun _ hz => hz.2
  have sm : ContDiffOn ℝ ∞ r U := by
    have d := D.smoothS.fderiv_of_isOpen D.isOpen (by simp : (∞ : WithTop ℕ∞)+1 ≤ ∞)
    exact ((D.smoothS.comp sm1.contDiffOn m1).sub
        (D.smoothS.comp sm0.contDiffOn m0)).sub
      (contDiffOn_fst.mul ((d.comp sm0.contDiffOn m0).clm_apply contDiffOn_snd.snd))
  let N := Metric.closedBall (0 : Vec m) B
  have mem {p : Vec m × Vec m} (hp : p ∈ K ×ˢ N) : ((0:ℝ),p) ∈ U :=
    ⟨hopen hp.1,by simpa [shifted] using hopen hp.1⟩
  obtain ⟨C,hC,bd⟩ := compact_flat (g := r) Uo (hk.prod (isCompact_closedBall _ B))
    (fun _ hp => mem hp) sm 2 (by
      rintro ⟨y,v⟩ hp j hj
      interval_cases j
      · simp [timeJet,r,shifted,base]
      · apply (timeJet_deriv Uo sm 0 0 (y,v) (mem hp)).unique
        have path := (hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id 0).smul_const v)
        have hpath : HasDerivAt (fun t : ℝ => y+t • v) v 0 := by simpa [Pi.add_def] using path
        have dh := (D.smoothS.contDiffAt (D.isOpen.mem_nhds (hopen hp.1))).differentiableAt (by simp)
        have ds : HasDerivAt (fun t : ℝ => D.s (y+t • v)) (fderiv ℝ D.s y v) 0 := by
          have dz : DifferentiableAt ℝ D.s (y+(0:ℝ) • v) := by simpa using dh
          simpa [Function.comp_def] using dz.hasFDerivAt.comp_hasDerivAt 0 hpath
        have H := (ds.sub_const (D.s y)).sub ((hasDerivAt_id 0).mul_const (fderiv ℝ D.s y v))
        simpa [timeJet,r,shifted,base,Pi.sub_def] using H)
  refine ⟨C,hC,?_⟩
  intro t y v ht hsmall hy hv
  obtain ⟨inU,bound⟩ := bd t (y,v) ht hsmall ⟨hy,by simpa [Metric.mem_closedBall] using hv⟩
  exact ⟨inU.2,bound⟩

theorem grad_continuousOn {f : Vec m → ℝ} {S : Set (Vec m)} (ho : IsOpen S)
    (hf : ContDiffOn ℝ ∞ f S) : ContinuousOn (grad f) S := by
  let R := (InnerProductSpace.toDual ℝ (Vec m)).symm
  have H := (hf.fderiv_of_isOpen ho (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).continuousOn
  have eqn : grad f = (fun l => R l) ∘ fderiv ℝ f := funext (grad_riesz f)
  rw [eqn]
  exact R.continuous.comp_continuousOn H

/-- On every compact interior base set, actual GD with bounded transverse
amplitude and an order-ε stable component supplies the sharpness equation
used by the covariance window, uniformly over all permitted states. -/
theorem sharp_increment (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K)
    (hopen : K ⊆ D.openSet) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ y a w, 0 ≤ δ → δ ≤ 1/C → y ∈ K → |a| ≤ B → ‖w‖ ≤ B →
      let ξ := δ • (a • D.v y) + δ^2 • w
      let z := (gd D (δ^2) (y,ξ)).1
      z ∈ D.openSet ∧ |D.s z-D.s y-δ^2*b D y+(δ*a)^2*(slope D y)^2/2| ≤ C*δ^3 := by
  obtain ⟨A,hA,hstep⟩ := tangent_step D hk hopen B
  have sh : ContDiff ℝ ∞ (hV D) := D.smoothH.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨M1,h1⟩ := hk.bddAbove_image (((grad_continuousOn D.isOpen D.smoothS).mono hopen).norm)
  obtain ⟨M2,h2⟩ := hk.bddAbove_image (((grad_continuousOn isOpen_univ sh.contDiffOn).mono
    (subset_univ K)).norm)
  let M := max 1 (max M1 M2)
  have hM : 1 ≤ M := le_max_left _ _
  let V := M + B^2/2*M
  let P := V+A
  obtain ⟨J,hJ,hobs⟩ := observable_taylor D hk hopen P
  let C := max (max A J) (J+M*A)
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hJC : J ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCC : J+M*A ≤ C := le_max_right _ _
  refine ⟨C,hA.trans hAC,?_⟩
  intro δ y a w hδ ht hy ha hw
  let z := (gd D (δ^2) (y,δ • (a • D.v y) + δ^2 • w)).1
  let dy := z-y
  let F := grad (hV D) y + (a^2/2) • grad D.s y
  change z ∈ D.openSet ∧ |D.s z-D.s y-δ^2*b D y+(δ*a)^2*(slope D y)^2/2| ≤ C*δ^3
  have small {L : ℝ} (hL : 1 ≤ L) (hLC : L ≤ C) : δ ≤ 1/L :=
    ht.trans (one_div_le_one_div_of_le (by linarith) hLC)
  have d1 : δ ≤ 1 := by simpa using small (L := 1) le_rfl (hA.trans hAC)
  have d2 : δ^2 ≤ δ := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr d1)]
  have d3 : δ^3 ≤ δ^2 := by nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr d1)]
  have d4 : (δ^2)^2 ≤ δ^3 := by nlinarith [mul_nonneg (pow_nonneg hδ 3) (sub_nonneg.mpr d1)]
  have herr : ‖dy+δ^2 • F‖ ≤ A*δ^3 := hstep δ y a w hδ (small hA hAC) hy ha hw
  have gs : ‖grad D.s y‖ ≤ M :=
    (h1 (mem_image_of_mem _ hy)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have gh : ‖grad (hV D) y‖ ≤ M :=
    (h2 (mem_image_of_mem _ hy)).trans ((le_max_right _ _).trans (le_max_right _ _))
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
    simpa [zy] using hopen hy
  have pos : 0 < δ^2 := sq_pos_of_ne_zero zero
  let v := (δ^2)⁻¹ • dy
  have vbound : ‖v‖ ≤ P := by
    rw [show ‖v‖ = ‖dy‖/δ^2 by
      simp [v,norm_smul,Real.norm_eq_abs,div_eq_inv_mul]]
    apply (div_le_iff₀ pos).mpr
    simpa only [mul_comm P (δ^2)] using disp
  have scale : δ^2 • v = dy := by simp [v,smul_smul,pos.ne']
  have zy : y+δ^2 • v = z := by rw [scale]; dsimp [dy]; abel
  obtain ⟨dom,R⟩ := hobs (δ^2) y v pos.le (d2.trans (small hJ hJC)) hy vbound
  rw [zy] at dom R
  refine ⟨dom,?_⟩
  have linear : δ^2 * fderiv ℝ D.s y v = fderiv ℝ D.s y dy := by
    calc
      _ = fderiv ℝ D.s y (δ^2 • v) := ((fderiv ℝ D.s y).map_smul (δ^2) v).symm
      _ = _ := congrArg (fderiv ℝ D.s y) scale
  rw [linear] at R
  have fval : fderiv ℝ D.s y F = -(b D y)+(a^2/2)*(slope D y)^2 := by
    rw [← grad_pairing]
    simp [F,inner_add_right,real_inner_smul_right,b,slope]
  have graderr : |fderiv ℝ D.s y (dy+δ^2 • F)| ≤ M*(A*δ^3) := by
    rw [← grad_pairing]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul gs herr (norm_nonneg _) (by linarith))
  change |D.s z-D.s y-δ^2*b D y+(δ*a)^2*(slope D y)^2/2| ≤ _
  calc
    _ = |(D.s z-D.s y-fderiv ℝ D.s y dy)+fderiv ℝ D.s y (dy+δ^2 • F)| := by
      rw [map_add,map_smul,smul_eq_mul,fval]; congr 1; ring
    _ ≤ |D.s z-D.s y-fderiv ℝ D.s y dy|+|fderiv ℝ D.s y (dy+δ^2 • F)| := abs_add_le _ _
    _ ≤ J*(δ^2)^2+M*(A*δ^3) := add_le_add R graderr
    _ ≤ C*δ^3 := by
      nlinarith [mul_le_mul_of_nonneg_left d4 (by linarith : 0 ≤ J),
        mul_le_mul_of_nonneg_right hCC (pow_nonneg hδ 3)]

/-- Physical coordinates version. The current iterate is arbitrary in the
specified tube. No recurrence, endpoint, or trajectory-control hypothesis is
used for this local Taylor law. -/
theorem physical_sharp_increment (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K)
    (hopen : K ⊆ D.openSet) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε y ξ, 0 < ε → ε ≤ (1/C)^2 → y ∈ K →
      ‖ξ‖ ≤ B*Real.sqrt ε → ‖perp D y ξ‖ ≤ B*ε →
      let z := (gd D ε (y,ξ)).1
      z ∈ D.openSet ∧ |D.s z-D.s y-ε*b D y+(inner ℝ (D.v y) ξ)^2*(slope D y)^2/2|
        ≤ C*(Real.sqrt ε)^3 := by
  obtain ⟨C,hC,step⟩ := sharp_increment D hk hopen B
  refine ⟨C,hC,?_⟩
  intro ε y ξ he ht hy hn hp
  let δ := Real.sqrt ε
  have hd : 0 < δ := Real.sqrt_pos.mpr he
  have sq : δ^2 = ε := Real.sq_sqrt he.le
  have ht' : δ ≤ 1/C := by
    have hc : 0 < 1/C := by positivity
    nlinarith
  let x := inner ℝ (D.v y) ξ
  let a := x/δ
  let w := ε⁻¹ • perp D y ξ
  have ha : |a| ≤ B := by
    rw [show |a| = |x|/δ by simp [a,abs_div,abs_of_pos hd]]
    apply (div_le_iff₀ hd).mpr
    exact (abs_real_inner_le_norm _ _).trans (by simpa [D.unit y (hopen hy)] using hn)
  have hw : ‖w‖ ≤ B := by
    rw [show ‖w‖ = ‖perp D y ξ‖/ε by simp [w,norm_smul,Real.norm_eq_abs,abs_of_pos he,div_eq_inv_mul]]
    exact (div_le_iff₀ he).mpr hp
  have amp : δ*a = x := by dsimp [a]; field_simp
  have split : δ • (a • D.v y) + δ^2 • w = ξ := by
    rw [smul_smul,amp,sq,show ε • w = perp D y ξ by simp [w,smul_smul,he.ne']]
    dsimp [perp,x]
    abel
  have H := step δ y a w hd.le ht' hy ha hw
  dsimp only at H
  rwa [split,sq,amp] at H

#print axioms sharp_increment
#print axioms physical_sharp_increment

end EoS.R5.Flat.SharpStep

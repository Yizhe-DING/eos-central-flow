module
public import EoS.R5FlatProjector
public import EoS.R5FlatSharpStep

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Stable
open Set Filter Spectrum
open scoped ContDiff Topology
variable {m q : ℕ}

private def project (D : Data m q) (y : Vec m) := ContinuousLinearMap.id ℝ _ - topProjector D y

private theorem project_apply (D : Data m q) (y : Vec m) (x : Vec (q+1)) :
    project D y x = perp D y x := rfl

/-- The linearized physical normal step, projected on the stable complement,
contracts precisely with the spectral gap, including when that space is zero. -/
theorem linear_contraction (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) (x : Vec (q+1)) :
    ‖perp D y (x - hessian D y x)‖ ≤ (1-D.gap)*‖perp D y x‖ := by
  let v := D.v y
  let a := inner ℝ v x
  let w := perp D y x
  have unit : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq,D.unit y hy]; norm_num
  have orth : inner ℝ v w = 0 := by
    change inner ℝ v (x-inner ℝ v x • v) = 0
    rw [inner_sub_right,real_inner_smul_right,unit,mul_one,sub_self]
  let W : stableSpace D y := ⟨w,orth⟩
  have orth' : inner ℝ v (w-hessian D y w) = 0 := maps_stable D y hy W.property
  have eig : hessian D y v = D.s y • v := (hessian_eq D y v).trans (D.eig y hy)
  have spl : x = a • v + w := by simp [a,w,perp,v]
  have van : project D y v = 0 := by
    change v - inner ℝ v v • v = 0
    rw [unit,one_smul,sub_self]
  have same : project D y (w-hessian D y w) = w-hessian D y w := by
    change _ - inner ℝ v (w-hessian D y w) • v = _
    rw [orth',zero_smul,sub_zero]
    rfl
  have decomp : x-hessian D y x = (a - a*D.s y) • v + (w-hessian D y w) := by
    conv_lhs => rw [spl,map_add,map_smul,eig,smul_smul]
    rw [sub_smul]; abel
  rw [← project_apply,decomp,map_add,map_smul,van,smul_zero,zero_add,same]
  exact ((stableStep D y hy).le_opNorm W).trans
    (mul_le_mul_of_nonneg_right (stable_contraction D y hy) (norm_nonneg W))

private theorem gd_smooth (D : Data m q) :
    ContDiff ℝ ∞ (fun z : ℝ × Pt m q => gd D z.1 z.2) := by
  have G := D.smoothG
  have H := D.smoothH
  let T (z : ℝ × Pt m q) u := loss D z.1 (u,z.2.2)
  let N (z : ℝ × Pt m q) u := loss D z.1 (z.2.1,u)
  have st : ContDiff ℝ ∞ (Function.uncurry T) := by
    unfold T Function.uncurry loss
    fun_prop
  have sn : ContDiff ℝ ∞ (Function.uncurry N) := by
    unfold N Function.uncurry loss
    fun_prop
  have dt := ContDiff.fderiv (m:=∞) (n:=∞) (f:=T) (g:=fun z : ℝ × Pt m q => z.2.1) st
    (contDiff_snd.fst) (by simp)
  have dn := ContDiff.fderiv (m:=∞) (n:=∞) (f:=N) (g:=fun z : ℝ × Pt m q => z.2.2) sn
    (contDiff_snd.snd) (by simp)
  simp only [gd,grad_riesz]
  exact (contDiff_snd.fst.sub ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.comp dt)).prodMk
    (contDiff_snd.snd.sub ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.comp dn))

private theorem gd_zero_valley (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    gd D 0 (y,0) = (y,0) := by
  have t : grad (fun z => D.g (z,0)) y = 0 := by
    apply ext_inner_right ℝ
    intro w
    rw [grad_pairing,inner_zero_left]
    exact (SharpStep.slice_tangent D.smoothG y w 0).trans (SharpStep.tangent_zero D y hy w)
  simp [gd,loss,t,(D.flat y hy).2]

private abbrev ambient (m q : ℕ) := ℝ × Pt m q
private def projected (D : Data m q) (p : ambient m q) :=
  let z := gd D p.1 p.2
  project D z.1 z.2
private def domain (D : Data m q) := {p : ambient m q | (gd D p.1 p.2).1 ∈ D.openSet}
private theorem open_domain (D : Data m q) : IsOpen (domain D) :=
  D.isOpen.preimage (gd_smooth D).continuous.fst
private theorem sm_projected (D : Data m q) : ContDiffOn ℝ ∞ (projected D) (domain D) := by
  have PS : ContDiffOn ℝ ∞ (project D) D.openSet := contDiffOn_const.sub (topProjector_smooth D)
  have P := PS.comp (gd_smooth D).fst.contDiffOn
    (show MapsTo (fun z : ambient m q => (gd D z.1 z.2).1) (domain D) D.openSet from fun _ h => h)
  exact P.clm_apply (gd_smooth D).snd.contDiffOn

private theorem normal_derivative (D : Data m q) (y : Vec m) :
    HasFDerivAt (fun x => (gd D 0 (y,x)).2) (ContinuousLinearMap.id ℝ _ - hessian D y) 0 := by
  have sm : ContDiff ℝ ∞ (fun x => D.g (y,x)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have d := (sm.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).differentiable (by simp) (0 : Vec (q+1))
  have gradD := (InnerProductSpace.toDual ℝ (Vec (q+1))).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0 d.hasFDerivAt
  simpa [gd,loss,grad_riesz,hessian,Function.comp_def,Pi.sub_def] using (hasFDerivAt_id (0 : Vec (q+1))).sub gradD

private theorem projected_derivative (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) (x : Vec (q+1)) :
    fderiv ℝ (projected D) (0,y,0) (0,0,x) = perp D y (x-hessian D y x) := by
  let inc := fun w : Vec (q+1) => ((0:ℝ),y,w)
  let i : Vec (q+1) →L[ℝ] ambient m q := (0 : Vec (q+1) →L[ℝ] ℝ).prod
    ((0 : Vec (q+1) →L[ℝ] Vec m).prod (ContinuousLinearMap.id ℝ _))
  have di : HasFDerivAt inc i 0 := (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have origin : inc 0 ∈ domain D := by change (gd D 0 (y,0)).1 ∈ D.openSet; rw [gd_zero_valley D y hy]; exact hy
  have df := ((sm_projected D).contDiffAt ((open_domain D).mem_nhds origin)).differentiableAt (by simp)
  have dg := ((gd_smooth D).differentiable (by simp) (inc 0)).hasFDerivAt.comp 0 di
  have dproj : DifferentiableAt ℝ (project D) (gd D 0 (y,0)).1 := by
    rw [gd_zero_valley D y hy]
    exact (contDiffAt_const.sub ((topProjector_smooth D).contDiffAt (D.isOpen.mem_nhds hy))).differentiableAt (by simp)
  have chain := dproj.hasFDerivAt.comp 0 dg.fst
  have evalu := chain.clm_apply (normal_derivative D y)
  have eqn := (df.hasFDerivAt.comp 0 di).unique evalu
  have val := congrArg (fun l : Vec (q+1) →L[ℝ] Vec (q+1) => l x) eqn
  rw [← project_apply,map_sub]
  simpa [i,inc,gd_zero_valley D y hy,ContinuousLinearMap.comp_apply] using val

/-- The first derivative is uniformly Lipschitz on a smaller ball. Taylor's
inequality then holds for any two points in that same ball. -/
private theorem neighborhood_estimates {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : V → Z} {U : Set V} {c : V}
    (op : IsOpen U) (hc : c ∈ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ (L J : NNReal) (ρ : ℝ), 0 < ρ ∧ Metric.ball c ρ ⊆ U ∧
      LipschitzOnWith L f (Metric.ball c ρ) ∧
      ∀ a ∈ Metric.ball c ρ, ∀ b ∈ Metric.ball c ρ,
        ‖f b - f a - fderiv ℝ f a (b-a)‖ ≤ (J:ℝ)*‖b-a‖^2 := by
  have sm := hf.contDiffAt (op.mem_nhds hc)
  obtain ⟨L,V₁,mem₁,lip₁⟩ := (sm.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  have sd := (hf.fderiv_of_isOpen op (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).contDiffAt (op.mem_nhds hc)
  obtain ⟨J,V₂,mem₂,lip₂⟩ := (sd.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  obtain ⟨ρ,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds hc) (inter_mem mem₁ mem₂))
  refine ⟨L,J,ρ,hr,fun a ha => (sub ha).1,lip₁.mono (fun a ha => (sub ha).2.1),?_⟩
  intro a ha b hb
  have seg := (convex_ball c ρ).segment_subset ha hb
  have est := (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le' (f:=f) (φ:=fderiv ℝ f a)
    (fun z hz => (hf.contDiffAt (op.mem_nhds (sub (seg hz)).1)).differentiableAt (by simp))
    (fun z hz => (lip₂.norm_sub_le (sub (seg hz)).2.2 (sub ha).2.2).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) J.coe_nonneg))
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  simpa [pow_two,mul_assoc] using est

/-- The moving stable projection of an actual Cartesian GD step. The constants
work for every incoming base point, normal, and tilt in the stated neighborhood.
The output base point belongs to the domain automatically. -/
theorem one_step (D : Data m q) (y₀ : Vec m) (h₀ : y₀ ∈ D.openSet) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ∀ (ε : ℝ) (y : Vec m) (x : Vec (q+1)),
      0 ≤ ε → ε < ρ → ‖y-y₀‖ < ρ → ‖x‖ < ρ →
      let z := gd D ε (y,x)
      z.1 ∈ D.openSet ∧ ‖perp D z.1 z.2‖ ≤ (1-D.gap)*‖perp D y x‖+K*(ε+‖x‖^2) := by
  let c : ambient m q := (0,y₀,0)
  have origin : c ∈ domain D := by
    change (gd D 0 (y₀,0)).1 ∈ D.openSet
    rw [gd_zero_valley D y₀ h₀]; exact h₀
  obtain ⟨L,J,r,hr,inside,lip,taylor⟩ := neighborhood_estimates (open_domain D) origin (sm_projected D)
  obtain ⟨s,hs,small⟩ := Metric.mem_nhds_iff.mp (D.isOpen.mem_nhds h₀)
  refine ⟨1+L+J,min r s,by positivity,lt_min hr hs,?_⟩
  intro ε y x he hes hy hx
  have near : y ∈ D.openSet := small (show dist y y₀ < s from (dist_eq_norm y y₀).symm ▸ (lt_min_iff.mp hy).2)
  let a : ambient m q := (0,y,0)
  let b : ambient m q := (0,y,x)
  let e : ambient m q := (ε,y,x)
  have mema : a ∈ Metric.ball c r := by
    simpa [a,c,Metric.mem_ball,Prod.dist_eq,dist_eq_norm] using (lt_min_iff.mp hy).1
  have memb : b ∈ Metric.ball c r := by
    simpa [b,c,Metric.mem_ball,Prod.dist_eq,dist_eq_norm,max_lt_iff] using
      And.intro (lt_min_iff.mp hy).1 (lt_min_iff.mp hx).1
  have meme : e ∈ Metric.ball c r := by
    simpa [e,c,Metric.mem_ball,Prod.dist_eq,dist_eq_norm,max_lt_iff,abs_of_nonneg he] using
      And.intro (lt_min_iff.mp hes).1 (And.intro (lt_min_iff.mp hy).1 (lt_min_iff.mp hx).1)
  have shift : ‖projected D e - projected D b‖ ≤ (L:ℝ)*ε := by
    simpa [e,b,Prod.norm_def,abs_of_nonneg he,max_eq_left he] using lip.norm_sub_le meme memb
  have base : projected D a = 0 := by simp [a,projected,gd_zero_valley D y near]
  have rem : ‖projected D b - perp D y (x - hessian D y x)‖ ≤ (J:ℝ)*‖x‖^2 := by
    have H := taylor a mema b memb
    rw [base,sub_zero] at H
    simpa [a,b,Prod.norm_def,projected_derivative D y near x] using H
  have triangle (u w : Vec (q+1)) : ‖u‖ ≤ ‖u-w‖+‖w‖ := by
    simpa using norm_add_le (u-w) w
  refine ⟨inside meme,?_⟩
  change ‖projected D e‖ ≤ _
  calc
    _ ≤ ‖projected D e - projected D b‖ + ‖projected D b‖ := triangle _ _
    _ ≤ L*ε + (‖projected D b - perp D y (x-hessian D y x)‖ + ‖perp D y (x-hessian D y x)‖) :=
      add_le_add shift (triangle _ _)
    _ ≤ L*ε+(J*‖x‖^2+(1-D.gap)*‖perp D y x‖) :=
      add_le_add le_rfl (add_le_add rem (linear_contraction D y near x))
    _ ≤ _ := by nlinarith only [he,sq_nonneg ‖x‖,mul_nonneg L.coe_nonneg (sq_nonneg ‖x‖),mul_nonneg J.coe_nonneg he]

/-- Up to any exit from the local tube, the actual iterates remember the
initial stable component geometrically.  B bounds the actual forcing
ε+‖xⱼ‖² before the requested iterate; no future or lower amplitude bound enters. -/
theorem orbit_bound (D : Data m q) (y₀ : Vec m) (h₀ : y₀ ∈ D.openSet) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ∀ (ε : ℝ) (p : Pt m q) (B : ℝ) (n : ℕ),
      0 ≤ ε → ε < ρ →
      (∀ j < n, let z := (gd D ε)^[j] p
        ‖z.1-y₀‖ < ρ ∧ ‖z.2‖ < ρ ∧ ε+‖z.2‖^2 ≤ B) →
      let z := (gd D ε)^[n] p
      ‖perp D z.1 z.2‖ ≤ (1-D.gap)^n * ‖perp D p.1 p.2‖ +
        (1-(1-D.gap)^n) * (K*B/D.gap) := by
  obtain ⟨K,ρ,hK,hρ,step⟩ := one_step D y₀ h₀
  refine ⟨K,ρ,hK,hρ,?_⟩
  intro ε p B n he hes path
  let z (j : ℕ) := (gd D ε)^[j] p
  let w (j : ℕ) := ‖perp D (z j).1 (z j).2‖
  let r := 1-D.gap
  have hr : 0 ≤ r := sub_nonneg.mpr D.gap_le_one
  let M := K*B/D.gap
  have flux : K*B = (1-r)*M := by
    change K*B = (1-(1-D.gap))*(K*B/D.gap)
    field_simp [D.gap_pos.ne']; ring
  change w n ≤ r^n * w 0 + (1-r^n)*M
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => path j (Nat.lt_succ_of_lt hj))
    obtain ⟨hy,hx,hb⟩ := path n (Nat.lt_succ_self n)
    have bound := (step ε (z n).1 (z n).2 he hes hy hx).2
    have recursion : z (n+1) = gd D ε (z n) := Function.iterate_succ_apply' ..
    have update : w (n+1) ≤ r*w n+K*B := by
      change ‖perp D (z (n+1)).1 (z (n+1)).2‖ ≤ _
      rw [recursion]
      exact bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hK.le))
    calc
      _ ≤ r*w n + K*B := update
      _ ≤ r*(r^n*w 0+(1-r^n)*M)+K*B := add_le_add (mul_le_mul_of_nonneg_left prev hr) le_rfl
      _ = _ := by rw [flux,pow_succ]; ring

#print axioms orbit_bound
#print axioms one_step
#print axioms linear_contraction
end EoS.R5.Flat.Stable

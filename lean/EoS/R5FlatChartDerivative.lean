module
public import EoS.R5FlatLocalChart
public import EoS.R5FlatVectorCenter
public import EoS.R5FlatMixedJet

/- Linearization of genuine GD in a moving normal chart, translated by its
full, generally nonzero stable and critical center. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Flat.ChartDerivative
open Filter Set
open scoped ContDiff Topology
open Spectrum VectorCenter
variable {m q : ℕ}

abbrev N (q : ℕ) := Vec (q+1)
abbrev Family (m q : ℕ) := Vec m → N q →L[ℝ] N q

def physical (D : Data m q) (A : Family m q) (y : Vec m) (p : ℝ × N q) :=
  gd D p.1 (y,p.1 • center D y + A y p.2)

def translated (D : Data m q) (A : Family m q) (y : Vec m) (p : ℝ × N q) :=
  (physical D A y p).2 - p.1 • center D (physical D A y p).1

def normal (D : Data m q) (A : Family m q) (y : Vec m) (p : ℝ × N q) :=
  (A (physical D A y p).1).inverse (translated D A y p)

def lin (D : Data m q) (A : Family m q) (y : Vec m) : N q →L[ℝ] N q :=
  (A y).inverse.comp ((ContinuousLinearMap.id ℝ _ - hessian D y).comp (A y))

private theorem physical_zero (D : Data m q) (A : Family m q) (y : Vec m) (hy : y ∈ D.openSet) :
    physical D A y (0,0) = (y,0) := by simp [physical,ScalarGraph.gd_base D y hy]

private theorem physical_reg (D : Data m q) (A : Family m q) (y : Vec m) :
    ContDiff ℝ ∞ (physical D A y) := by
  let loc (p : ℝ × N q) : ℝ × Pt m q := (p.1,y,p.1 • center D y + A y p.2)
  have hc : ContDiff ℝ ∞ loc := contDiff_fst.prodMk (contDiff_const.prodMk
    ((contDiff_fst.smul contDiff_const).add ((A y).contDiff.comp contDiff_snd)))
  exact (ScalarGraph.gd_smooth D).comp hc

private theorem combine_partials {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F} (h : DifferentiableAt ℝ f (0,0))
    {L : E →L[ℝ] F} (ht : HasDerivAt (fun t : ℝ => f (t,0)) 0 0)
    (hx : HasFDerivAt (fun x => f (0,x)) L 0) :
    HasFDerivAt f (L.comp (ContinuousLinearMap.snd ℝ ℝ E)) (0,0) := by
  let d := fderiv ℝ f (0,0)
  have time : d (1,0) = 0 := (h.hasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ => (t,(0:E))) 0
    ((hasDerivAt_id 0).prodMk (hasDerivAt_const _ _))).unique ht
  have space := (h.hasFDerivAt.comp (f:=fun x : E => ((0:ℝ),x)) 0
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) (0:ℝ) (0:E))).unique hx
  have div (x : E) : d (0,x) = L x := congrArg (fun l : E →L[ℝ] F => l x) space
  have de : d = L.comp (ContinuousLinearMap.snd ℝ ℝ E) := by
    apply ContinuousLinearMap.ext
    rintro ⟨t,x⟩
    change d (t,x) = L x
    rw [show (t,x) = t • ((1:ℝ),(0:E)) + (0,x) by simp,map_add,map_smul,time,smul_zero,zero_add,div]
  exact de ▸ h.hasFDerivAt

private theorem normal_derivative (D : Data m q) (y : Vec m) :
    HasFDerivAt (fun x => (gd D 0 (y,x)).2) (ContinuousLinearMap.id ℝ _ - hessian D y) 0 := by
  have sm : ContDiff ℝ ∞ (fun x => D.g (y,x)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have d := (sm.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).differentiable (by simp) (0 : N q)
  have gradD := (InnerProductSpace.toDual ℝ (N q)).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0 d.hasFDerivAt
  simpa [gd,loss,grad_riesz,hessian,Function.comp_def,Pi.sub_def] using (hasFDerivAt_id (0 : N q)).sub gradD

private theorem time_slice (D : Data m q) (A : Family m q) (y : Vec m) (hy : y ∈ D.openSet) :
    HasDerivAt (fun t : ℝ => translated D A y (t,0)) 0 0 := by
  obtain ⟨R,hR,eqn⟩ := center_moving_quadratic D y hy
  have line : ContDiffAt ℝ ∞ (fun t : ℝ => (t,y)) 0 := contDiffAt_id.prodMk contDiffAt_const
  have ne := line.continuousAt.tendsto.eventually eqn
  have rd := ((hR.comp (f:=fun t : ℝ => (t,y)) 0 line).differentiableAt (by simp)).hasDerivAt
  have d : HasDerivAt (fun t : ℝ => t^2 • R (t,y)) 0 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).pow 2).smul rd
    simp at h
    exact h
  apply d.congr_of_eventuallyEq
  filter_upwards [ne] with t ht
  simpa [translated,physical,VectorCenter.movingDefect,VectorCenter.updated] using ht

theorem normal_linearization (D : Data m q) (A : Family m q) (y : Vec m)
    (hy : y ∈ D.openSet) (hA : ContDiffAt ℝ ∞ A y) (inv : (A y).IsInvertible) :
    HasFDerivAt (normal D A y) ((lin D A y).comp (ContinuousLinearMap.snd ℝ ℝ (N q))) (0,0) := by
  let slow (p : ℝ × N q) := (physical D A y p).1
  have at0 : slow (0,0) = y := by unfold slow; rw [physical_zero D A y hy]
  have pc := (physical_reg D A y).contDiffAt (x:=((0:ℝ),(0:N q)))
  have cc := (center_smooth D y hy).contDiffAt (D.isOpen.mem_nhds hy)
  have cs : ContDiffAt ℝ ∞ (fun z => center D (slow z)) ((0:ℝ),(0:N q)) :=
    (at0.symm ▸ cc).comp (f:=slow) (0,0) pc.fst
  have tr : ContDiffAt ℝ ∞ (translated D A y) (0,0) := pc.snd.sub (contDiffAt_fst.smul cs)
  have dQ := combine_partials (tr.differentiableAt (by simp)) (time_slice D A y hy)
    (L:=(ContinuousLinearMap.id ℝ _ - hessian D y).comp (A y)) (by
      have der := (by simpa using normal_derivative D y : HasFDerivAt (fun x => (gd D 0 (y,x)).2)
        (ContinuousLinearMap.id ℝ _ - hessian D y) (A y 0)).comp 0 (A y).hasFDerivAt
      simpa [translated,physical,Function.comp_def] using der)
  have sa : ContDiffAt ℝ ∞ (fun p => A (slow p)) ((0:ℝ),(0:N q)) :=
    (at0.symm ▸ hA).comp (f:=slow) (0,0) pc.fst
  have ai : (A (slow (0,0))).IsInvertible := at0 ▸ inv
  have si := ai.contDiffAt_map_inverse (𝕜:=ℝ) (n:=∞)
  have di := ((si.comp (f:=fun z => A (slow z)) ((0:ℝ),(0:N q)) sa).differentiableAt (by simp)).hasFDerivAt
  have result := di.clm_apply dQ
  have zero : translated D A y (0,0) = 0 := by simp [translated,physical_zero D A y hy]
  unfold normal
  change HasFDerivAt (fun p => (A (slow p)).inverse (translated D A y p)) _ (0,0)
  simpa [zero,Function.comp_def,at0,lin,ContinuousLinearMap.comp_assoc] using result

abbrev W (D : Data m q) (y₀ : Vec m) := stableSpace D y₀
abbrev Param (D : Data m q) (y₀ : Vec m) := ℝ × W D y₀
abbrev State (D : Data m q) (y₀ : Vec m) := (Vec m × Param D y₀) × ℝ

/-- Linear change (ε,w,x) ↦ (ε,w+x v₀), using the fixed stable fibre. -/
def insert (D : Data m q) (y₀ : Vec m) : (Param D y₀ × ℝ) →L[ℝ] (ℝ × N q) :=
  ((ContinuousLinearMap.fst ℝ ℝ (W D y₀)).comp (ContinuousLinearMap.fst ℝ (Param D y₀) ℝ)).prod
    (((stableSpace D y₀).subtypeL.comp ((ContinuousLinearMap.snd ℝ ℝ (W D y₀)).comp
      (ContinuousLinearMap.fst ℝ (Param D y₀) ℝ))) +
      (ContinuousLinearMap.snd ℝ (Param D y₀) ℝ).smulRight (D.v y₀))

def slowOut (D : Data m q) (y₀ : Vec m) (A : Family m q) (p : State D y₀) :=
  (physical D A p.1.1 (insert D y₀ (p.1.2,p.2))).1

def critOut (D : Data m q) (y₀ : Vec m) (A : Family m q) (p : State D y₀) :=
  inner ℝ (D.v y₀) (normal D A p.1.1 (insert D y₀ (p.1.2,p.2)))

def stableOut (D : Data m q) (y₀ : Vec m) (A : Family m q) (p : State D y₀) : Param D y₀ :=
  (p.1.2.1,(stableSpace D y₀).orthogonalProjectionOnto (normal D A p.1.1 (insert D y₀ (p.1.2,p.2))))

def stableLin (D : Data m q) (y₀ : Vec m) (A : Family m q) (y : Vec m) : W D y₀ →L[ℝ] W D y₀ :=
  (stableSpace D y₀).orthogonalProjectionOnto.comp ((lin D A y).comp (stableSpace D y₀).subtypeL)

private theorem inner_transfer (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) {u : N q}
    (sg : D.v y = u ∨ D.v y = -u) (w : N q) :
    inner ℝ u (hessian D y w) = D.s y * inner ℝ u w := by
  let f := fun x => D.g (y,x)
  have sm : ContDiff ℝ ∞ f := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have sym : inner ℝ u (hessian D y w) = inner ℝ (hessian D y u) w := by
    rw [real_inner_comm,hessian_inner,hessian_inner]; exact sm.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  have eig := D.eig y hy; rw [← hessian_eq] at eig
  have eu : hessian D y u = D.s y • u := by rcases sg with eq | eq <;> simpa [eq] using eig
  rw [sym,eu,real_inner_smul_left]

private theorem column_identities (D : Data m q) (y₀ y : Vec m) (hy : y ∈ D.openSet)
    (A : Family m q) (inv : (A y).IsInvertible) {u : N q} (top : A y (D.v y₀) = u)
    (sign : D.v y = u ∨ D.v y = -u) (pres : ∀ w, inner ℝ u (A y w) = inner ℝ (D.v y₀) w) :
    lin D A y (D.v y₀) = (1-D.s y) • D.v y₀ ∧
      ∀ w, inner ℝ (D.v y₀) (lin D A y w) = (1-D.s y)*inner ℝ (D.v y₀) w := by
  have eig := D.eig y hy; rw [← hessian_eq] at eig
  have eu : hessian D y u = D.s y • u := by rcases sign with eq | eq <;> simpa [eq] using eig
  constructor
  · change (A y).inverse (A y (D.v y₀) - hessian D y (A y (D.v y₀))) = _
    rw [top,eu,show u - D.s y • u = (1-D.s y) • u by rw [sub_smul,one_smul],← top,map_smul,inv.inverse_apply_self]
  · intro w
    rw [← pres (lin D A y w)]
    change inner ℝ u (A y ((A y).inverse (A y w - hessian D y (A y w)))) = _
    rw [inv.self_apply_inverse,inner_sub_right,inner_transfer D y hy sign,pres]
    ring

private theorem perp_top (D : Data m q) (y₀ : Vec m) :
    (stableSpace D y₀).orthogonalProjectionOnto (D.v y₀) = 0 := by
  apply (Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr
  intro w hw
  change inner ℝ (D.v y₀) w = 0 at hw
  exact (real_inner_comm _ _).trans hw

/-- In the order (ε,w,x) the parameter-stable derivative has exactly the block
(I,S,0); the critical derivative has no stable or step-size forcing. -/
theorem mixed_derivatives (D : Data m q) (y₀ y : Vec m) (h₀ : y₀ ∈ D.openSet) (hy : y ∈ D.openSet)
    (A : Family m q) (hA : ContDiffAt ℝ ∞ A y) (inv : (A y).IsInvertible) {u : N q}
    (top : A y (D.v y₀) = u) (sign : D.v y = u ∨ D.v y = -u)
    (pres : ∀ w, inner ℝ u (A y w) = inner ℝ (D.v y₀) w) :
    HasFDerivAt (fun z : Param D y₀ × ℝ => critOut D y₀ A ((y,z.1),z.2))
      ((1-D.s y) • ContinuousLinearMap.snd ℝ (Param D y₀) ℝ) (0,0) ∧
    HasFDerivAt (fun z : Param D y₀ × ℝ => stableOut D y₀ A ((y,z.1),z.2))
      ((Mixed.block (stableLin D y₀ A y)).comp (ContinuousLinearMap.fst ℝ (Param D y₀) ℝ)) (0,0) := by
  have d0 := normal_linearization D A y hy hA inv
  have d : HasFDerivAt (normal D A y) ((lin D A y).comp (ContinuousLinearMap.snd ℝ ℝ (N q))) ((insert D y₀) (0,0)) := by
    rw [show (insert D y₀) (0,0) = (0,0) from (insert D y₀).map_zero]; exact d0
  have der := d.comp (0,0) (insert D y₀).hasFDerivAt
  obtain ⟨col,row⟩ := column_identities D y₀ y hy A inv top sign pres
  have unit : inner ℝ (D.v y₀) (D.v y₀) = 1 := by rw [real_inner_self_eq_norm_sq,D.unit y₀ h₀]; norm_num
  constructor
  · have c := (innerSL ℝ (D.v y₀)).hasFDerivAt.comp (0,0) der
    apply c.congr_fderiv
    apply ContinuousLinearMap.ext
    rintro ⟨⟨t,w⟩,x⟩
    change inner ℝ (D.v y₀) (lin D A y (w.val+x • D.v y₀)) = (1-D.s y) * x
    have orth : inner ℝ (D.v y₀) w.val = 0 := w.property
    rw [row,inner_add_right,real_inner_smul_right,unit,mul_one,orth,zero_add]
  · have p := (stableSpace D y₀).orthogonalProjectionOnto.hasFDerivAt.comp (0,0) der
    let time := (ContinuousLinearMap.fst ℝ ℝ (W D y₀)).comp (ContinuousLinearMap.fst ℝ (Param D y₀) ℝ)
    apply (time.hasFDerivAt.prodMk p).congr_fderiv
    apply ContinuousLinearMap.ext
    rintro ⟨⟨t,w⟩,x⟩
    apply Prod.ext
    · change t = t + 0; simp
    · change (stableSpace D y₀).orthogonalProjectionOnto (lin D A y (w.val+x • D.v y₀)) = 0 + stableLin D y₀ A y w
      rw [map_add,map_smul,col,map_add,map_smul,map_smul,perp_top,smul_zero,smul_zero,add_zero,zero_add]
      rfl

private theorem hessian_reg (D : Data m q) : ContDiff ℝ ∞ (hessian D) := by
  let G (p : Pt m q) := (gd D 0 p).2
  have sm : ContDiff ℝ ∞ G :=
    ((ScalarGraph.gd_smooth D).comp (contDiff_const.prodMk contDiff_id)).snd
  have hf : ContDiff ℝ ∞ (fun y : Vec m => fderiv ℝ (fun x => G (y,x)) 0) :=
    sm.fderiv contDiff_const (by simp)
  have h (y : Vec m) : hessian D y = ContinuousLinearMap.id ℝ _ - fderiv ℝ (fun x => G (y,x)) 0 := by
    change _ = _ - fderiv ℝ (fun x => (gd D 0 (y,x)).2) 0
    rw [(normal_derivative D y).fderiv]; abel
  rw [funext h]; exact contDiff_const.sub hf

theorem stableLin_reg (D : Data m q) (y₀ y : Vec m) (A : Family m q)
    (hA : ContDiffAt ℝ ∞ A y) (inv : (A y).IsInvertible) :
    ContDiffAt ℝ ∞ (stableLin D y₀ A) y := by
  have hi := inv.contDiffAt_map_inverse (𝕜:=ℝ) (n:=∞)
  have si : ContDiffAt ℝ ∞ (fun z => (A z).inverse) y := hi.comp (f:=A) y hA
  have sl : ContDiffAt ℝ ∞ (lin D A) y := si.clm_comp
    (((contDiffAt_const (c:=ContinuousLinearMap.id ℝ (N q))).sub (hessian_reg D).contDiffAt).clm_comp hA)
  exact (contDiffAt_const (c:=(stableSpace D y₀).orthogonalProjectionOnto)).clm_comp (sl.clm_comp contDiffAt_const)

theorem stableLin_base (D : Data m q) (y₀ : Vec m) (h₀ : y₀ ∈ D.openSet) (A : Family m q)
    (base : A y₀ = ContinuousLinearMap.id ℝ _) : stableLin D y₀ A y₀ = stableStep D y₀ h₀ := by
  apply ContinuousLinearMap.ext
  intro w
  change (stableSpace D y₀).orthogonalProjectionOnto ((A y₀).inverse (A y₀ w.val - hessian D y₀ (A y₀ w.val))) = _
  rw [base,ContinuousLinearMap.inverse_id]
  exact (stableSpace D y₀).orthogonalProjectionOnto_mem_subspace_eq_self (stableStep D y₀ h₀ w)

/-- In fixed coordinates obtained from the moving eigenline, the stable operator
is a strict contraction near the base point in the ORIGINAL fixed fibre norm. -/
theorem local_gap (D : Data m q) (y₀ : Vec m) (h₀ : y₀ ∈ D.openSet) :
    ∃ (U : Set (Vec m)) (u : Vec m → N q) (A : Family m q), IsOpen U ∧ y₀ ∈ U ∧ U ⊆ D.openSet ∧
        ContDiffOn ℝ ∞ A U ∧ A y₀ = ContinuousLinearMap.id ℝ _ ∧
        ∀ y ∈ U, (A y).IsInvertible ∧ A y (D.v y₀) = u y ∧
          (D.v y = u y ∨ D.v y = -u y) ∧ (∀ w, inner ℝ (u y) (A y w) = inner ℝ (D.v y₀) w) ∧
          ‖stableLin D y₀ A y‖ < 1 ∧ 1-D.s y ≠ 1 ∧ ‖stableLin D y₀ A y‖ < |1-D.s y| := by
  obtain ⟨O,u,A,op,inside,subO,_,sa,base,geom,_⟩ := LocalChart.local_chart D y₀ h₀
  have scont : ContinuousAt (stableLin D y₀ A) y₀ := (stableLin_reg D y₀ y₀ A ((sa y₀ inside).contDiffAt (op.mem_nhds inside))
    (geom y₀ inside).1).continuousAt
  have sn := ContinuousAt.norm (f:=stableLin D y₀ A) scont
  have ss := ((D.smoothS y₀ h₀).contDiffAt (D.isOpen.mem_nhds h₀)).continuousAt
  have mag : ContinuousAt (fun y => |1-D.s y|) y₀ := (continuousAt_const.sub ss).abs
  have baseK : ‖stableLin D y₀ A y₀‖ ≤ 1 - D.gap := by rw [stableLin_base D y₀ h₀ A base]; exact stable_contraction D y₀ h₀
  have s1 : 1 < D.s y₀ := by linarith [D.top_sep y₀ h₀,D.gap_le_one]
  have lt1 : ‖stableLin D y₀ A y₀‖ < 1 := by linarith [D.gap_pos]
  have ltM : ‖stableLin D y₀ A y₀‖ < |1-D.s y₀| := by rw [abs_of_neg (by linarith)]; linarith [D.top_sep y₀ h₀]
  have near : ∀ᶠ y in 𝓝 y₀, y ∈ O ∧ ‖stableLin D y₀ A y‖ < 1 ∧ ‖stableLin D y₀ A y‖ < |1-D.s y| :=
    (show ∀ᶠ y in 𝓝 y₀, y ∈ O from op.mem_nhds inside).and
    ((sn.eventually_lt continuousAt_const lt1).and (sn.eventually_lt mag ltM))
  obtain ⟨U,subU,uo,uin⟩ := mem_nhds_iff.mp near
  have sub : U ⊆ O := fun y hy => (subU hy).1
  refine ⟨U,u,A,uo,uin,sub.trans subO,sa.mono sub,base,?_⟩
  intro y hy
  obtain ⟨iv,top,sg,pres⟩ := geom y (sub hy)
  exact ⟨iv,top,sg,pres,(subU hy).2.1,by linarith [D.top_sep y (subO (sub hy)),D.gap_le_one],(subU hy).2.2⟩

#print axioms normal_linearization
#print axioms mixed_derivatives
#print axioms local_gap

end EoS.R5.Flat.ChartDerivative

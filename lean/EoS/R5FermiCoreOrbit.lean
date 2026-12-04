module
public import EoS.R5FermiCoreStatement
public import EoS.R5FlatSharpStep
public import EoS.R5FlatProjector

/-! The inverse chart is used only at physical points in its open target.
A compact base set has a uniform step and fiber radius with this property. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Set Filter Metric
open scoped ContDiff Topology
variable {m q d : ℕ}

theorem source_zero (D : Data m q d) {y : Vec m} (hy : y ∈ D.flat.openSet) :
    (y,0) ∈ D.chart.source := by
  rw [D.source_eq]
  exact ⟨hy,by simpa using D.radius_pos⟩

private theorem pull_zero (D : Data m q d) {y : Vec m} (hy : y ∈ D.flat.openSet) :
    fderiv ℝ D.flat.g (y,0) = 0 := by
  apply ContinuousLinearMap.ext
  rintro ⟨v,w⟩
  have t := Flat.SharpStep.tangent_zero D.flat y hy v
  have n := Flat.SharpStep.slice_normal D.flat.smoothG y 0 w
  unfold Flat.SharpStep.dir at *
  rw [← Flat.grad_pairing,(D.flat.flat y hy).2,inner_zero_left] at n
  calc fderiv ℝ D.flat.g (y,0) (v,w) =
        fderiv ℝ D.flat.g (y,0) ((v,0)+(0,w)) := by simp
       _ = 0 := by rw [map_add,t,← n,add_zero]

theorem grad_zero (D : Data m q d) {y : Vec m} (hy : y ∈ D.flat.openSet) :
    Flat.grad D.g (D.chart (y,0)) = 0 := by
  let z := D.chart (y,0)
  have source := source_zero D hy
  have tz : z ∈ D.chart.target := D.chart.map_source source
  have inv : D.chart.symm z = (y,0) := D.chart.left_inv source
  have eqn : D.g =ᶠ[𝓝 z] D.flat.g ∘ D.chart.symm := by
    filter_upwards [D.chart.open_target.mem_nhds tz] with w hw
    simpa [D.chart.right_inv hw] using D.pull_g _ (D.chart.map_target hw)
  have dinv := ((D.inverse_smooth z tz).contDiffAt (D.chart.open_target.mem_nhds tz)).differentiableAt (by simp)
  change Flat.grad D.g z = 0
  rw [Flat.grad_riesz,eqn.fderiv_eq,fderiv_comp _ (D.flat.smoothG.differentiable (by simp) _) dinv,
    inv,pull_zero D hy,ContinuousLinearMap.zero_comp,map_zero]

theorem conjugate_step (D : Data m q d) (ε : ℝ) (p : Pt m q) :
    Cone.step (asCone D) ε p = D.chart.symm (gd D ε (D.chart p)) := by
  change Robust.step (reference D) ε p + (_ - Robust.step (reference D) ε p) = _
  abel

theorem displacement_eq (D : Data m q d) {p : Pt m q} (hp : p ∈ D.chart.source) :
    displacement D (D.chart p) = D.frame p.1 p.2 := by
  rw [displacement,D.chart.left_inv hp,D.chart_eq p hp,add_sub_cancel_left]

private theorem grad_cont_at (D : Data m q d) {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ ∞ f D.chart.target) {z} (hz : z ∈ D.chart.target) :
    ContinuousAt (Flat.grad f) z := by
  have smooth := (hf z hz).contDiffAt (D.chart.open_target.mem_nhds hz)
  have der := smooth.fderiv_right (by simp : (0 : WithTop ℕ∞)+1 ≤ ∞)
  rw [show Flat.grad f = (InnerProductSpace.toDual ℝ _).symm ∘ fderiv ℝ f from funext (Flat.grad_riesz f)]
  exact (InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp der.continuousAt

private theorem gd_split (D : Data m q d) {z} (h : z ∈ D.chart.target) (ε : ℝ) :
    gd D ε z = z - (Flat.grad D.g z + ε • Flat.grad D.h z) := by
  have d₁ := ((D.g_smooth z h).contDiffAt (D.chart.open_target.mem_nhds h)).differentiableAt (by simp)
  have d₂ := ((D.h_smooth z h).contDiffAt (D.chart.open_target.mem_nhds h)).differentiableAt (by simp)
  have expr := d₁.hasFDerivAt.add (d₂.hasFDerivAt.const_smul ε)
  unfold gd
  simp_rw [Flat.grad_riesz]
  rw [show (fun v => D.g v+ε*D.h v) = D.g+ε • D.h from rfl,expr.fderiv,map_add,map_smul]

/-- Every small physical step over the compact base has an actual inverse
chart image. No coordinate-orbit estimates enter the radius construction. -/
theorem compact_step_domain (D : Data m q d) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) :
    ∃ r : ℝ, 0<r ∧ ∀ y ∈ S, ∀ ε ξ, |ε|<r → ‖ξ‖<r →
      (y,ξ) ∈ D.chart.source ∧ gd D ε (D.chart (y,ξ)) ∈ D.chart.target := by
  let X := Vec m × (ℝ × Vec (q+1))
  let p (x : X) : Pt m q := (x.1,x.2.2)
  let z (x : X) := D.chart (p x)
  let G (x : X) := gd D x.2.1 (z x)
  let good := {x : X | p x ∈ D.chart.source ∧ G x ∈ D.chart.target}
  have localMem (y : Vec m) (hy : y ∈ S) : (y,(0,0)) ∈ interior good := by
    let x : X := (y,0,0)
    have src : p x ∈ D.chart.source := source_zero D (sub hy)
    have hz : z x ∈ D.chart.target := D.chart.map_source src
    have cp : Continuous p := continuous_fst.prodMk continuous_snd.snd
    have cz : ContinuousAt z x :=
      (D.chart.continuousOn.continuousAt (D.chart.open_source.mem_nhds src)).comp cp.continuousAt
    have cε : ContinuousAt (fun x : X => x.2.1) x := continuous_snd.fst.continuousAt
    have cg : ContinuousAt G x := by
      have aux := cz.sub (((grad_cont_at D D.g_smooth hz).comp cz).add
        (cε.smul ((grad_cont_at D D.h_smooth hz).comp cz)))
      apply aux.congr_of_eventuallyEq
      filter_upwards [cz (D.chart.open_target.mem_nhds hz)] with a ha using gd_split D ha _
    have g0 : G x = z x := by
      change gd D 0 (D.chart (y,0)) = D.chart (y,0)
      rw [gd_split D hz,grad_zero D (sub hy),zero_smul,add_zero,sub_zero]
    rw [mem_interior_iff_mem_nhds]
    have h₁ : ∀ᶠ a in 𝓝 x, p a ∈ D.chart.source := cp.continuousAt (D.chart.open_source.mem_nhds src)
    have h₂ : ∀ᶠ a in 𝓝 x, G a ∈ D.chart.target := cg (D.chart.open_target.mem_nhds (g0.symm ▸ hz))
    exact h₁.and h₂
  obtain ⟨U,V,_,op,Uin,Vin,inside⟩ := generalized_tube_lemma hs
    (isCompact_singleton (X:=ℝ × Vec (q+1)) (x:=0)) isOpen_interior (n:=interior good)
    (by rintro ⟨y,a⟩ ⟨hy,ha⟩; have ha' : a=0 := ha; subst a; exact localMem y hy)
  obtain ⟨r,hr,ballin⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (Vin (mem_singleton _)))
  refine ⟨r,hr,?_⟩
  intro y hy ε ξ he hn
  apply interior_subset (inside (a:=(y,(ε,ξ))) ⟨Uin hy,ballin ?_⟩)
  simpa [Metric.mem_ball,Prod.dist_eq,dist_eq_norm,Real.norm_eq_abs] using And.intro he hn

/-- Finite-prefix conjugacy with the original Euclidean iteration. -/
theorem orbit_eq (D : Data m q d) (ε : ℝ) (p : Pt m q) (n : ℕ)
    (inside : ∀ j < n, let a := (Cone.step (asCone D) ε)^[j] p
      gd D ε (D.chart a) ∈ D.chart.target) :
    orbit D ε p n = D.chart ((Cone.step (asCone D) ε)^[n] p) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have prev := ih (fun j hj => inside j (Nat.lt_succ_of_lt hj))
    rw [orbit,Function.iterate_succ_apply',← orbit,prev,Function.iterate_succ_apply',conjugate_step,
      D.chart.right_inv (inside k (Nat.lt_succ_self _))]

#print axioms grad_zero
#print axioms compact_step_domain
#print axioms displacement_eq
#print axioms orbit_eq
end EoS.R5.FermiCore

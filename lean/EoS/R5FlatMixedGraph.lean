module
public import EoS.R5FlatRadialJet
public import EoS.R5FlatDivision

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.MixedGraph
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
abbrev Param (X : Type*) := ℝ × X
abbrev Base (Y X : Type*) := Y × Param X
abbrev State (Y X : Type*) := Base Y X × ℝ
abbrev Ray (Y X : Type*) := ℝ × Base Y X

/-- The updated valley and parameter-stable coordinates are evaluated at the
same physical input as the scalar critical coordinate. -/
structure Chart (Y X : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] where
  move : State Y X → Base Y X
  normal : State Y X → ℝ
  smove : ContDiff ℝ ∞ move
  snormal : ContDiff ℝ ∞ normal

/-- Linear data on the zero section. The valley coordinate can have a nonzero
normal derivative; only the parameter-stable output must annihilate this input. -/
structure Jets (F : Chart Y X) (m : Y → ℝ) (S : Y → X →L[ℝ] X) (U : Set Y) : Prop where
  move0 : ∀ y ∈ U, F.move ((y,0),0)=(y,0)
  normal0 : ∀ y ∈ U, F.normal ((y,0),0)=0
  critical : ∀ y ∈ U, HasDerivAt (fun x : ℝ => F.normal ((y,0),x)) (m y) 0
  stable : ∀ y ∈ U, HasFDerivAt (fun z : Param X × ℝ => (F.move ((y,z.1),z.2)).2)
    ((Mixed.block (S y)).comp (ContinuousLinearMap.fst ℝ (Param X) ℝ)) (0,0)
  sm : ContDiffOn ℝ ∞ m U
  sS : ContDiffOn ℝ ∞ S U
  gap : ∀ y ∈ U, ‖S y‖ ≤ 1 ∧ m y ≠ 1 ∧ ‖S y‖ < |m y|

def raw (F : Chart Y X) (B : Base Y X → ℝ) (z : State Y X) := F.normal z-B (F.move z)
def defect (F : Chart Y X) (B : Base Y X → ℝ) (z : Base Y X) := raw F B (z,B z)
def radial (z : Ray Y X) : Base Y X := (z.2.1,z.1 • z.2.2)
def diag {n : ℕ} (T : Y → StableForm (Param X) n) (z : Base Y X) := T z.1 (fun _ => z.2)

private theorem sm_raw (F : Chart Y X) {B : Base Y X → ℝ} (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (raw F B) := F.snormal.sub (hB.comp F.smove)
private theorem sm_defect (F : Chart Y X) {B : Base Y X → ℝ} (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (defect F B) := (sm_raw F hB).comp (contDiff_id.prodMk hB)
private theorem sm_radial : ContDiff ℝ ∞ (radial (Y:=Y) (X:=X)) :=
  contDiff_snd.fst.prodMk (contDiff_fst.smul contDiff_snd.snd)
private theorem sm_diag {n : ℕ} {T : Y → StableForm (Param X) n} (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (diag T) := by
  let E := StableForm (Param X) n
  let ev := (ContinuousLinearMap.id ℝ E).flipMultilinear
  have h : ContDiff ℝ ∞ ev := ContinuousMultilinearMap.contDiff (𝕜:=ℝ)
    (ι:=Fin n) (E:=fun _ => Param X) (F:=E →L[ℝ] ℝ) ev
  exact (h.comp (contDiff_pi.mpr fun _ => contDiff_snd)).clm_apply (hT.comp contDiff_fst)

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
private theorem diag_radial {n : ℕ} (T : Y → StableForm (Param X) n) (t : ℝ) (y : Y) (p : Param X) :
    diag T (y,t • p) = t^n*diag T (y,p) := by
  simpa [diag] using (T y).map_smul_univ (fun _ => t) (fun _ => p)

private theorem slice_der {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : ℝ × W → Z} (hf : ContDiff ℝ ∞ f) (z : W) :
    HasDerivAt (fun t : ℝ => f (t,z)) (fderiv ℝ f (0,z) (1,0)) 0 :=
  (((hf.differentiable (by simp)) (0,z)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) z)))

private theorem normal_raw {F : Chart Y X} {m S U} (J : Jets F m S U) (y : Y) (hy : y ∈ U)
    {B : Base Y X → ℝ} (hB : ContDiff ℝ ∞ B) (B0 : ∀ v, B (v,0)=0) :
    fderiv ℝ (raw F B) ((y,0),0) (0,1) = m y := by
  let line := fun x : ℝ => (((y,0),x) : State Y X)
  have curve : HasDerivAt line (0,1) 0 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have dM := ((F.smove.differentiable (by simp)) (line 0)).hasFDerivAt.comp_hasDerivAt 0 curve
  have zp := (J.stable y hy).comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) (0:Param X)).prodMk (hasDerivAt_id _))
  have zero : (fderiv ℝ F.move (line 0) (0,1)).2 = 0 := by
    have sndD := (ContinuousLinearMap.snd ℝ Y (Param X)).hasFDerivAt.comp_hasDerivAt 0 dM
    simpa using sndD.unique zp
  let v := (fderiv ℝ F.move (line 0) (0,1)).1
  have tangent : fderiv ℝ F.move (line 0) (0,1) = (v,0) := Prod.ext rfl zero
  have vanish : fderiv ℝ B (y,0) (v,0) = 0 := by
    have e := ((hB.differentiable (by simp)) (y,0)).hasFDerivAt.comp y
      (f:=fun v : Y => (v,(0:Param X))) ((hasFDerivAt_id (𝕜:=ℝ) y).prodMk (hasFDerivAt_const (0:Param X) y))
    have eqn : (fun z : Y => B (z,0)) = (fun _ => 0) := funext B0
    have diff : fderiv ℝ (fun z : Y => B (z,0)) y = 0 := by rw [eqn]; simp
    simpa using congrArg (fun l : Y →L[ℝ] ℝ => l v) (e.fderiv.symm.trans diff)
  have dB := ((hB.differentiable (by simp)) (F.move (line 0))).hasFDerivAt.comp_hasDerivAt 0 dM
  have rawD := (((sm_raw F hB).differentiable (by simp)) (line 0)).hasFDerivAt.comp_hasDerivAt 0 curve
  have out := rawD.unique ((J.critical y hy).sub dB)
  simpa only [line,J.move0 y hy,tangent,vanish,sub_zero] using out

private def stepRay (F : Chart Y X) (G : Base Y X → ℝ) (z : Ray Y X) :=
  F.move (radial z,G (radial z))
private theorem sm_stepRay (F : Chart Y X) {G : Base Y X → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (stepRay F G) := F.smove.comp (sm_radial.prodMk (hG.comp sm_radial))

private theorem step_zero {F : Chart Y X} {m S U} (J : Jets F m S U) (y : Y) (hy : y ∈ U)
    {G : Base Y X → ℝ} (G0 : ∀ v, G (v,0)=0) (p : Param X) : stepRay F G (0,y,p) = (y,0) := by
  simp [stepRay,radial,G0,J.move0 y hy]

variable [CompleteSpace X]

private theorem output_derivative {F : Chart Y X} {m S U} (J : Jets F m S U) (y : Y) (hy : y ∈ U)
    {G : Base Y X → ℝ} (hG : ContDiff ℝ ∞ G) (G0 : ∀ v, G (v,0)=0) (p : Param X) :
    Division.quotient (fun z => (stepRay F G z).2) (0,y,p) = Mixed.block (S y) p := by
  have path : HasDerivAt (fun t : ℝ => t • p) p 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const p
  have derG := ((hG.differentiable (by simp)) (y,(0:ℝ) • p)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0:ℝ) y).prodMk path)
  have start : ((0:ℝ) • p, G (y,(0:ℝ) • p)) = (0,0) := by simp [G0]
  have move := (start.symm ▸ J.stable y hy).comp_hasDerivAt 0 (path.prodMk derG)
  rw [Division.quotient_zero]
  exact (slice_der (sm_stepRay F hG).snd (y,p)).unique move

/-- The factor on the radius is smooth in all direction and base parameters,
including at a zero direction and at a zero signed radius. -/
def Factored (F : Chart Y X) (B : Base Y X → ℝ) (n : ℕ) (R : Ray Y X → ℝ) :=
  ∀ (t : ℝ) (y : Y) (p : Param X), defect F B (y,t • p)=t^n*R (t,y,p)

/-- One step of the graph transform: solve the full parameter/stable tensor,
add its diagonal, and gain one order on every signed ray simultaneously. -/
theorem raise_order (F : Chart Y X) {m S} (J : Jets F m S Set.univ)
    {B : Base Y X → ℝ} {R : Ray Y X → ℝ} (hB : ContDiff ℝ ∞ B) (hR : ContDiff ℝ ∞ R)
    (B0 : ∀ y, B (y,0)=0) (n : ℕ) (hn : 0 < n) (old : Factored F B n R) :
    ∃ (T : Y → StableForm (Param X) n) (Q : Ray Y X → ℝ), ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ Q ∧
      (∀ y, m y • T y - (T y).compContinuousLinearMap (fun _ => Mixed.block (S y)) = -Mixed.leading (defect F B) n y) ∧
      let G := fun z => B z+diag T z
      ContDiff ℝ ∞ G ∧ (∀ y, G (y,0)=0) ∧ Factored F G (n+1) Q := by
  let f := defect F B
  have hf := sm_defect F hB
  obtain ⟨T,Treg,solve⟩ := Mixed.parameter_stable_smooth isOpen_univ m S
    (fun y => -Mixed.leading f n y) J.sm J.sS (Mixed.leading_smooth f hf n).neg.contDiffOn J.gap
  have hT := contDiffOn_univ.mp Treg
  let G (z : Base Y X) := B z+diag T z
  have hG : ContDiff ℝ ∞ G := hB.add (sm_diag hT)
  have G0 (y : Y) : G (y,0)=0 := by
    have e := diag_radial T 0 y (0:Param X)
    simpa [G,B0,zero_pow hn.ne'] using e
  let src (z : Ray Y X) : State Y X := (radial z,B (radial z))
  let dst (z : Ray Y X) : State Y X := (radial z,G (radial z))
  let d (z : Ray Y X) := Division.secant (raw F B) (src z,dst z) (0,1)
  let V := fun z : Ray Y X => (stepRay F G z).2
  let v := Division.quotient V
  let Q (z : Ray Y X) := R z + diag T z.2*d z - diag T ((stepRay F G z).1,v z)
  have hsrc : ContDiff ℝ ∞ src := sm_radial.prodMk (hB.comp sm_radial)
  have hdst : ContDiff ℝ ∞ dst := sm_radial.prodMk (hG.comp sm_radial)
  have hd : ContDiff ℝ ∞ d := ((Division.secant_smooth (sm_raw F hB)).comp (hsrc.prodMk hdst)).clm_apply contDiff_const
  have hv : ContDiff ℝ ∞ v := Division.quotient_smooth (sm_stepRay F hG).snd
  have hQ : ContDiff ℝ ∞ Q := (hR.add (((sm_diag hT).comp contDiff_snd).mul hd)).sub
    ((sm_diag hT).comp ((sm_stepRay F hG).fst.prodMk hv))
  have d0 (y : Y) (p : Param X) : d (0,y,p)=m y := by
    simp only [d,src,dst,radial,zero_smul,B0,G0,Division.secant_diag]
    exact normal_raw J y (Set.mem_univ _) hB B0
  have zero (y : Y) (p : Param X) : Q (0,y,p)=0 := by
    have hc := Mixed.leading_diagonal hf n y p (fun t => R (t,y,p))
      (hR.comp (contDiff_id.prodMk contDiff_const)) (fun t => old t y p)
    have he := congrArg (fun T : StableForm (Param X) n => T (fun _ => p)) (solve y (Set.mem_univ _))
    change m y * diag T (y,p) - diag T (y,Mixed.block (S y) p) = -Mixed.leading f n y (fun _ => p) at he
    rw [hc] at he
    change R (0,y,p)+diag T (y,p)*d (0,y,p)-diag T ((stepRay F G (0,y,p)).1,v (0,y,p))=0
    rw [d0,step_zero J y (Set.mem_univ _) G0,show v (0,y,p)=Mixed.block (S y) p from output_derivative J y (Set.mem_univ _) hG G0 p]
    linarith only [he,mul_comm (m y) (diag T (y,p))]
  refine ⟨T,Division.quotient Q,hT,Division.quotient_smooth hQ,fun y => solve y (Set.mem_univ _),hG,G0,?_⟩
  intro t y p
  let z : Ray Y X := (t,y,p)
  have jump := Division.secant_factor (sm_raw F hB) (src z) (dst z)
  have diff : dst z-src z = (t^n*diag T (y,p)) • ((0,1):State Y X) := by
    apply Prod.ext
    · simp [src,dst]
    · change G (y,t • p)-B (y,t • p) = _
      simp [G,diag_radial]
  rw [diff,map_smul,smul_eq_mul] at jump
  have orig : raw F B (src z) = t^n*R z := old t y p
  rw [orig] at jump
  change raw F B (dst z)-t^n*R z = (t^n*diag T (y,p))*d z at jump
  have dz : V z=t • v z := by
    have out := Division.factor (sm_stepRay F hG).snd t (y,p)
    simpa only [step_zero J y (Set.mem_univ _) G0,sub_zero] using out
  have eval : diag T (stepRay F G z) = t^n*diag T ((stepRay F G z).1,v z) := by
    change diag T ((stepRay F G z).1,V z) = _
    rw [dz,diag_radial]
  have actual : defect F G (y,t • p)=raw F B (dst z)-diag T (stepRay F G z) := by
    change _ - (B _ + diag T _) = _ - B _-diag T _
    rw [sub_add_eq_sub_sub]; rfl
  have div := Division.factor hQ t (y,p)
  rw [zero,sub_zero,smul_eq_mul] at div
  calc _ = t^n*Q z := by rw [actual,eval]; dsimp only [Q]; linear_combination jump
       _ = _ := by rw [show Q z = t*Division.quotient Q z from div,pow_succ]; ring

/-- Finite-order invariant graphs, including all mixed powers of ε and the
stable modes. The n=1 correction also handles an uncentered critical tilt. -/
theorem arbitrary_order (F : Chart Y X) {m S} (J : Jets F m S Set.univ) (N : ℕ) :
    ∃ (B : Base Y X → ℝ) (R : Ray Y X → ℝ), ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ R ∧
      (∀ y, B (y,0)=0) ∧ Factored F B (N+1) R := by
  induction N with
  | zero =>
    let B : Base Y X → ℝ := fun _ => 0
    let f := defect F B ∘ radial
    have hf : ContDiff ℝ ∞ f := (sm_defect F (B:=B) contDiff_const).comp sm_radial
    refine ⟨B,Division.quotient f,contDiff_const,Division.quotient_smooth hf,fun _ => rfl,?_⟩
    intro t y p
    have zero : f (0,y,p)=0 := by simp [f,B,raw,defect,radial,J.normal0 y (Set.mem_univ _)]
    change f (t,y,p) = t^(0+1)*Division.quotient f (t,y,p)
    simpa only [zero,sub_zero,smul_eq_mul,Nat.zero_add,pow_one] using Division.factor hf t (y,p)
  | succ N ih =>
    obtain ⟨B,R,hB,hR,B0,fac⟩ := ih
    obtain ⟨T,Q,_,hQ,_,hG,G0,newfac⟩ := raise_order F J hB hR B0 (N+1) (by omega) fac
    exact ⟨_,Q,hG,hQ,G0,newfac⟩

#print axioms raise_order
#print axioms arbitrary_order
end EoS.R5.Flat.MixedGraph

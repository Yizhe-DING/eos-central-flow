module
public import EoS.R5FlatScalarGraph
public import EoS.R5FlatColdDefect

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Cold.NormalForm
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Variables are signed graph distance u, loss parameter ε, and base y. -/
abbrev Arg (V : Type*) := ℝ × ℝ × V

private def flip (z : Arg V) : Arg V := (z.2.1,z.1,z.2.2)
private theorem flip_smooth : ContDiff ℝ ∞ (flip (V := V)) :=
  contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd)

private def slice (f : Arg V → ℝ) (z : ℝ × V) := f (z.1,0,z.2)
private theorem slice_smooth {f : Arg V → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (slice f) :=
  hf.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

private def slopeAt (f : Arg V → ℝ) (y : V) := Division.quotient (slice f) (0,y)
private theorem slope_smooth {f : Arg V → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (slopeAt f) :=
  (Division.quotient_smooth (slice_smooth hf)).comp (contDiff_const.prodMk contDiff_id)

private theorem split {f : Arg V → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ B E : Arg V → ℝ, ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ E ∧
      ∀ u t y, f (u,t,y) = f (0,0,y)+u*slopeAt f y+u^2*B (u,t,y)+t*E (u,t,y) := by
  let q := Division.quotient (slice f)
  let B (z : Arg V) := Division.quotient q (z.1,z.2.2)
  let E (z : Arg V) := Division.quotient (f ∘ flip) (flip z)
  have sq : ContDiff ℝ ∞ q := Division.quotient_smooth (slice_smooth hf)
  refine ⟨B,E,(Division.quotient_smooth sq).comp (contDiff_fst.prodMk contDiff_snd.snd),
    (Division.quotient_smooth (hf.comp flip_smooth)).comp flip_smooth,?_⟩
  intro u t y
  have he := Division.factor (hf.comp flip_smooth) t (u,y)
  have ha := Division.factor (slice_smooth hf) u y
  have hb := Division.factor sq u y
  change f (u,t,y)-f (u,0,y) = t*E (u,t,y) at he
  change f (u,0,y)-f (0,0,y) = u*q (u,y) at ha
  change q (u,y)-slopeAt f y = u*B (u,t,y) at hb
  linear_combination he+ha+u*hb

def mult (F : Arg V → ℝ) (y : V) := Division.quotient F (0,0,y)
def quadratic (F : Arg V → ℝ) (y : V) :=
  Division.quotient (fun z : ℝ × V => Division.quotient F (z.1,0,z.2)) (0,y)
def changeCoord (F : Arg V → ℝ) (y : V) (u : ℝ) := u + (-quadratic F y/2)*u^2

/-- All factors are smooth even on the graph. The unsolved quadratic term
is multiplied by 1+m, the distance of the multiplier from the flip. -/
theorem smooth_factorization {F : Arg V → ℝ} {Y : Arg V → V}
    (hF : ContDiff ℝ ∞ F) (hY : ContDiff ℝ ∞ Y) :
    ∃ R E B : Arg V → ℝ, ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ B ∧
      ∀ u t y,
        let p : Arg V := (u,t,y)
        let m := mult F y
        changeCoord F (Y p) (F p) - m * changeCoord F y u =
          F (0,t,y)*R p + t*u*E p + u^3*B p -
            (quadratic F y/2)*(m-2)*(m+1)*u^2 +
            (quadratic F y - quadratic F (Y (0,0,y)))/2*m^2*u^2 := by
  let L := Division.quotient F
  have sL : ContDiff ℝ ∞ L := Division.quotient_smooth hF
  let a := quadratic F
  let m := mult F
  let c (y : V) := -a y/2
  have sa : ContDiff ℝ ∞ a := slope_smooth sL
  have sm : ContDiff ℝ ∞ m := sL.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have sc : ContDiff ℝ ∞ c := sa.neg.div_const 2
  let C := c ∘ Y
  have sC := sc.comp hY
  obtain ⟨G,H,sG,sH,expand⟩ := split sL
  obtain ⟨U,J,sU,sJ,delta⟩ := split sC
  let M (p : Arg V) := m p.2.2
  let A (p : Arg V) := a p.2.2
  let T (p : Arg V) := slopeAt C p.2.2+p.1*U p
  let D0 (p : Arg V) := A p+p.1*G p
  let R (p : Arg V) := 1+C p*(2*p.1*L p+F (0,p.2))
  let E (p : Arg V) := H p+p.1*J p*(M p)^2 + C p*p.1*H p*(L p+M p)
  let B (p : Arg V) := G p+T p*(M p)^2 + C p*D0 p*(L p+M p)
  have sM : ContDiff ℝ ∞ M := sm.comp contDiff_snd.snd
  have sA : ContDiff ℝ ∞ A := sa.comp contDiff_snd.snd
  have sT : ContDiff ℝ ∞ T := ((slope_smooth sC).comp contDiff_snd.snd).add (contDiff_fst.mul sU)
  have sD : ContDiff ℝ ∞ D0 := sA.add (contDiff_fst.mul sG)
  refine ⟨R,E,B,contDiff_const.add (sC.mul
    (((contDiff_const.mul contDiff_fst).mul sL).add
      (hF.comp (contDiff_const.prodMk contDiff_snd)))),
    (sH.add ((contDiff_fst.mul sJ).mul (sM.pow 2))).add (((sC.mul contDiff_fst).mul sH).mul (sL.add sM)),
    (sG.add (sT.mul (sM.pow 2))).add ((sC.mul sD).mul (sL.add sM)),?_⟩
  intro u t y
  let p : Arg V := (u,t,y)
  have fm : F p = F (0,t,y)+u*L p := by
    have H := Division.factor hF u (t,y)
    change F p-F (0,t,y)=u*L p at H
    linarith
  have em : L p-m y = u*D0 p+t*H p := by
    have h := expand u t y
    change L p = m y+u*a y+u^2*G p+t*H p at h
    dsimp only [D0,A,p]
    linear_combination h
  have cm : C p-c (Y (0,0,y)) = u*T p+t*J p := by
    have h := delta u t y
    change C p = c (Y (0,0,y))+u*slopeAt C y+u^2*U p+t*J p at h
    dsimp only [T,p]
    linear_combination h
  have quad : a y+c y*(m y)^2-m y*c y = -(a y/2)*(m y-2)*(m y+1) := by dsimp [c]; ring
  have base : c (Y (0,0,y))-c y = (a y-a (Y (0,0,y)))/2 := by dsimp [c]; ring
  change (F p+C p*(F p)^2)-m y*(u+c y*u^2) = F (0,t,y)*R p+t*u*E p+
    u^3*B p-a y/2*(m y-2)*(m y+1)*u^2+(a y-a (Y (0,0,y)))/2*(m y)^2*u^2
  rw [fm]
  dsimp only [R,E,B,M]
  change _ = F (0,t,y)*(1+C p*(2*u*L p+F (0,t,y)))+
    t*u*(H p+u*J p*m y^2+C p*u*H p*(L p+m y))+
    u^3*(G p+T p*m y^2+C p*D0 p*(L p+m y))-a y/2*(m y-2)*(m y+1)*u^2+
      (a y-a (Y (0,0,y)))/2*(m y)^2*u^2
  have du : D0 p = a y+u*G p := rfl
  linear_combination (u+C p*u^2*(L p+m y))*em+u^2*(m y)^2*cm+u^2*quad+u^2*du+u^2*(m y)^2*base

variable {m : ℕ}

def update (D : Data m 0) (B : Graph.Phase (Vec m) → ℝ) (p : Arg (Vec m)) :=
  gd D p.2.1 (p.2.2,(B p.2+p.1) • ScalarGraph.axis)
def signed (D : Data m 0) (B : Graph.Phase (Vec m) → ℝ) (p : Arg (Vec m)) :=
  (update D B p).2 0 - B (p.2.1,(update D B p).1)

private theorem update_smooth (D : Data m 0) {B : Graph.Phase (Vec m) → ℝ}
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (update D B) :=
  (ScalarGraph.gd_smooth D).comp (contDiff_snd.fst.prodMk
    (contDiff_snd.snd.prodMk (((hB.comp contDiff_snd).add contDiff_fst).smul contDiff_const)))

private theorem signed_smooth (D : Data m 0) {B : Graph.Phase (Vec m) → ℝ}
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (signed D B) := by
  let coord : Vec 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have sm := update_smooth D hB
  exact (coord.contDiff.comp sm.snd).sub (hB.comp (contDiff_snd.fst.prodMk sm.fst))

theorem signed_mult (D : Data m 0) {B : Graph.Phase (Vec m) → ℝ} (hB : ContDiff ℝ ∞ B)
    (B0 : ∀ y, B (0,y)=0) (y : Vec m) (hy : y ∈ D.openSet) :
    mult (signed D B) y = 1-D.s y := by
  have l1 : HasDerivAt (fun u : ℝ => ((u,0,y) : Arg (Vec m))) (1,0,0) 0 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have l2 : HasDerivAt (fun u : ℝ => ((0,y,u) : Graph.Domain (Vec m))) (0,0,1) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have L := (((signed_smooth D hB).differentiable (by simp)) (0,0,y)).hasFDerivAt.comp_hasDerivAt 0 l1
  let coord : Vec 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have sm : ContDiff ℝ ∞ (ScalarGraph.X D) := coord.contDiff.comp
    ((ScalarGraph.gd_smooth D).comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
      (contDiff_snd.snd.smul contDiff_const)))).snd
  have R := ((sm.differentiable (by simp)) (0,y,0)).hasFDerivAt.comp_hasDerivAt 0 l2
  have same : HasDerivAt (fun u => ScalarGraph.X D (0,y,u))
      (fderiv ℝ (signed D B) (0,0,y) (1,0,0)) 0 := by
    convert L using 1
    ext u
    simp [signed,update,ScalarGraph.X,B0]
  exact ((Division.quotient_zero (signed D B) (0,y)).trans (same.unique R)).trans
    (ScalarGraph.multiplier_eq D y hy)

/-- Off a smooth approximate graph of the genuine scalar-normal GD update,
the quadratic term is proportional to the sharpness distance s−2. -/
theorem actual_factorization (D : Data m 0) {G : Graph.Phase (Vec m) → ℝ} (hG : ContDiff ℝ ∞ G)
    (G0 : ∀ y, G (0,y)=0) :
    ∃ R E B : Arg (Vec m) → ℝ, ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ B ∧
      ∀ u t y, y ∈ D.openSet →
        let p : Arg (Vec m) := (u,t,y)
        let F := signed D G
        let z := update D G p
        changeCoord F z.1 (F p) - (1-D.s y)*changeCoord F y u =
          Graph.defect (ScalarGraph.Y D) (ScalarGraph.X D) G (t,y)*R p + t*u*E p + u^3*B p -
            (quadratic F y/2)*(1-D.s y-2)*(1-D.s y+1)*u^2 := by
  obtain ⟨R,E,B,sR,sE,sB,fac⟩ := smooth_factorization (signed_smooth D hG) (update_smooth D hG).fst
  refine ⟨R,E,B,sR,sE,sB,?_⟩
  intro u t y hy
  have base : (update D G (0,0,y)).1 = y := by
    simp [update,G0,ScalarGraph.gd_base D y hy]
  have zero : signed D G (0,t,y) = Graph.defect (ScalarGraph.Y D) (ScalarGraph.X D) G (t,y) := by
    simp [signed,update,Graph.defect,ScalarGraph.Y,ScalarGraph.X]
  simpa only [base,zero,signed_mult D hG G0 y hy,sub_self,zero_div,zero_mul,add_zero] using fac u t y

#print axioms smooth_factorization
#print axioms signed_mult
#print axioms actual_factorization
end EoS.R5.Flat.Cold.NormalForm

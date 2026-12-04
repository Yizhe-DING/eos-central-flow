module
public import EoS.R5ConeCriticalMixed
public import EoS.R5ConeCompact
public import EoS.R5ConeGraphMotion

/- Target: signed critical update for true cone orbits with the frozen
effective quartic coefficient. Progress: scalar cubic expansion with a
fourth-order error. Next: transport the sign to the next top eigenline. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Critical
open Flat (Vec Pt)
open Set
open scoped ContDiff
variable {m q : ℕ}

def tilt (D : Flat.Data m q) (y : Vec m) := test D.h ((y,D.v y),0)

def linearTilt (D : Flat.Data m q) (y : Vec m) :=
  tiltHess D y + 2*inner ℝ (Slaving.coupling D y) (Slaving.graph D 1 0 y)

private theorem projected_gd (D : Flat.Data m q) (y : Vec m) (ε : ℝ) (ξ : N q) :
    inner ℝ (D.v y) (Flat.gd D ε (y,ξ)).2 =
    inner ℝ (D.v y) ξ-test D.g ((y,D.v y),ξ)-ε*test D.h ((y,D.v y),ξ) := by
  have G : ContDiff ℝ ∞ (fun x => D.g (y,x)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have H : ContDiff ℝ ∞ (fun x => D.h (y,x)) := D.smoothH.comp (contDiff_const.prodMk contDiff_id)
  change inner ℝ (D.v y) (ξ - Flat.grad _ ξ) = _
  rw [inner_sub_right,real_inner_comm (Flat.grad _ ξ) (D.v y),Flat.grad_pairing]
  unfold Flat.loss test Flat.SharpStep.dir
  rw [fderiv_fun_add ((G.differentiable (by simp)) _) (((H.differentiable (by simp)) _).const_mul ε),
    fderiv_const_mul ((H.differentiable (by simp)) _) ε]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

/-- Incoming-unit-vector projection, including the actual stable offset and
the true transverse tilt. Error is fourth order for arbitrary stable entry. -/
theorem frozen_projection {mode : FiberBound} (D : Cone.Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ y ξ, 0 < δ → δ ≤ μ → y ∈ S →
      ‖ξ‖ ≤ A*δ → ‖Flat.perp D.flat y ξ‖ ≤ A*δ^2 →
      let z := step D (δ^2) (y,ξ)
      let x := inner ℝ (D.flat.v y) ξ
      let w := Flat.perp D.flat y ξ
      |inner ℝ (D.flat.v y) z.2 - ((1-D.flat.s y)*x - 3*Flat.phi D.flat y*x^2 -
        4*quartic D.flat y*x^3 - x*inner ℝ (Flat.cubicVector D.flat y) w -
        δ^2*tilt D.flat y - δ^2*x*tiltHess D.flat y)| ≤ C*δ^4 := by
  obtain ⟨J,c,hJ,hc,rem⟩ := compact_components D adm hs sub hA hA
  obtain ⟨L,hL,pure⟩ := critical_ray D.flat hs sub A
  obtain ⟨M,hM,mixed⟩ := critical_stable D.flat hs sub (A:=A)
  obtain ⟨V,hV,tilted⟩ := tilt_linear D.flat hs sub (A:=A)
  refine ⟨J+L+M+V,min 1 c,by positivity,lt_min one_pos hc,?_⟩
  intro δ y ξ hd ht hy hx hs'
  let v := D.flat.v y
  let x := inner ℝ v ξ
  let a := x/δ
  let w := Flat.perp D.flat y ξ
  let b := (δ^2)⁻¹ • w
  have unit : ‖v‖=1 := D.flat.unit y (sub hy)
  have ha : |a| ≤ A := by
    rw [show |a|=|x|/δ by simp [a,abs_div,abs_of_pos hd],div_le_iff₀ hd]
    exact (abs_real_inner_le_norm _ _).trans (by simpa [unit] using hx)
  have hb : ‖b‖ ≤ A := by
    rw [show ‖b‖=‖w‖/δ^2 by simp [b,norm_smul,div_eq_inv_mul]]
    exact (div_le_iff₀ (sq_pos_of_pos hd)).mpr hs'
  have orth : inner ℝ v b = 0 := by
    simp [b,w,Flat.perp,inner_sub_right,real_inner_smul_right,v,D.flat.unit y (sub hy)]
  have da : δ*a=x := by dsimp [a]; field_simp
  have db : δ^2 • b=w := by simp [b,smul_smul,hd.ne']
  have spl : x • v+w=ξ := by simp [w,Flat.perp,x,v]
  have cone := hs'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg x)) hA)
  obtain ⟨d1,dc⟩ := le_min_iff.mp ht
  have ec := (rem δ y ξ hd.le dc hy hx cone).2.1
  have e1 := pure δ y a hd.le d1 hy ha
  have e2 := mixed δ y a b hd.le d1 hy ha hb orth
  have e3 := tilted δ y a b hd.le d1 hy ha hb
  dsimp only at e1 e2 e3
  rw [da] at e1
  rw [da,db,spl] at e2 e3
  have cp : δ^3*a*inner ℝ (Flat.cubicVector D.flat y) b = x*inner ℝ (Flat.cubicVector D.flat y) w := by
    calc _ = (δ*a)*(δ^2*inner ℝ (Flat.cubicVector D.flat y) b) := by ring
         _ = x*inner ℝ (Flat.cubicVector D.flat y) (δ^2 • b) := by
           conv_rhs => rw [real_inner_smul_right]
           rw [da]
         _ = _ := by rw [db]
  rw [cp] at e2
  let f := test D.flat.g ((y,v),ξ)
  let r := test D.flat.g ((y,v),x • v)
  let h := test D.flat.h ((y,v),ξ)
  let h0 := tilt D.flat y
  let phi := Flat.phi D.flat y
  let psi := quartic D.flat y
  let s := D.flat.s y
  let d := tiltHess D.flat y
  let cw := inner ℝ (Flat.cubicVector D.flat y) w
  let err := inner ℝ v (D.remainder (δ^2) (y,ξ)).2
  let ξ' := (step D (δ^2) (y,ξ)).2
  have out : inner ℝ v ξ'=x-f-δ^2*h+err := by
    change inner ℝ v (((Flat.gd D.flat (δ^2) (y,ξ)).2+0)+(D.remainder (δ^2) (y,ξ)).2) = _
    rw [add_zero,inner_add_right,projected_gd]
  change |inner ℝ v ξ'-((1-s)*x-3*phi*x^2-4*psi*x^3-x*cw-δ^2*h0-δ^2*x*d)| ≤ _
  rw [out,show x-f-δ^2*h+err - ((1-s)*x-3*phi*x^2-4*psi*x^3-x*cw-δ^2*h0-δ^2*x*d) =
    ((err-(r-(s*x+3*phi*x^2+4*psi*x^3)))-(f-r-x*cw))-δ^2*(h-h0-x*d) by ring]
  apply (abs_sub ..).trans
  apply (add_le_add (abs_sub ..) le_rfl).trans
  apply (add_le_add (add_le_add (abs_sub ..) le_rfl) le_rfl).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg δ)]
  exact (add_le_add (add_le_add (add_le_add ec e1) e2)
    (mul_le_mul_of_nonneg_left e3 (sq_nonneg δ))).trans (by ring_nf; exact le_rfl)

/-- Algebraic substitution holds for arbitrary stable error e = w - w*.
The unmatched entry term is retained explicitly. -/
theorem eliminate_stable (D : Flat.Data m q) (y : Vec m) (hy : y ∈ D.openSet) (ε x : ℝ)
    (w : N q) :
    4*quartic D y*x^3 + x*inner ℝ (Flat.cubicVector D y) w + ε*x*tiltHess D y =
    4*Flat.psiEff D y*x^3 + ε*x*linearTilt D y +
       x*inner ℝ (Flat.cubicVector D y) (w-Slaving.graph D ε x y) := by
  have pairing (e a : ℝ) : inner ℝ (Flat.cubicVector D y) (Slaving.graph D e a y) =
      2*inner ℝ (Slaving.coupling D y) (Slaving.graph D e a y) := by
    simp [Slaving.coupling,Flat.perp,real_inner_smul_left,inner_sub_left,Slaving.graph_orth D e a y hy]
  have eff := Slaving.effective_quartic D y hy
  change _/6+2*inner ℝ (Slaving.coupling D y) (Slaving.graph D 0 1 y)=_ at eff
  have psi : 4*quartic D y+inner ℝ (Flat.cubicVector D y) (Slaving.graph D 0 1 y) = 4*Flat.psiEff D y := by
    rw [pairing]
    unfold quartic radial
    linarith only [eff]
  rw [inner_sub_right,Slaving.graph_decomposition D ε x y,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,← psi,pairing 1 0]
  unfold linearTilt
  ring

#print axioms frozen_projection
#print axioms eliminate_stable
end EoS.R5.Cone.Critical

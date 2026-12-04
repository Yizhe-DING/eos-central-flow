module

public import EoS.R4ExtraStatement
public import EoS.R4ScaledCalculus
public import EoS.R3ExtensionStatement
public import EoS.R3Geometry

@[expose] public section
noncomputable section
namespace EoS.R4
open Set
open scoped ContDiff

private theorem normal_poly (a b c r : ℝ) :
    deriv (fun v => c+a*v+b*v^2/2) r=a+b*r := by
  let d := hasDerivAt_id r
  have H := ((d.const_mul a).const_add c).add (((d.pow 2).const_mul b).div_const 2)
  change deriv (fun v : ℝ => c+a*v+b*v^2/2) r=_
  convert H.deriv using 1 <;> try rfl
  simp; ring

def slopeModel (z : ℝ) := 1+Real.sin z/2
def jetModel (lam φ ψ H v : ℝ) : Data where
  s p := 2+slopeModel p.2*p.1+lam*p.1^2/2
  φ _ := φ
  ψ _ := ψ
  B _ := 0
  h p := -v*p.2+(-1)*p.1+H*p.1^2/2
  smoothS := by unfold slopeModel; fun_prop
  smoothPhi := contDiff_const
  smoothPsi := contDiff_const
  smoothB := contDiff_const
  smoothH := by fun_prop
  sheet := by simp
  slopeBounds := ⟨1/2,3/2,by norm_num,fun z => by
    change 1/2 ≤ deriv (fun r : ℝ => 2+slopeModel z*r+lam*r^2/2) 0 ∧ _
    simp only [normal_poly,mul_zero,add_zero]; unfold slopeModel; constructor <;> linarith [Real.neg_one_le_sin z,Real.sin_le_one z]⟩

private theorem jets (lam φ ψ H v : ℝ) (z : ℝ) :
    let D := jetModel lam φ ψ H v
    slope D z=slopeModel z ∧ rr D.s z=lam ∧ normalH D z= -1 ∧ rr D.h z=H ∧ speed D z=v := by
  dsimp only
  have d2 (a b c : ℝ) : deriv (deriv (fun r : ℝ => c+a*r+b*r^2/2)) 0 = b := by
    rw [funext (normal_poly a b c)]
    simp
  simp only [slope,rr,normalH,speed,jetModel,normal_poly,d2,mul_zero,add_zero]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_div,add_zero,true_and]
  simp

theorem free_jets : FreeJetsStatement := by
  intro lam φ ψ H v
  let D := jetModel lam φ ψ H v
  have d (z : ℝ) := jets lam φ ψ H v z
  have slopeFn : slope D=slopeModel := funext (fun z => (d z).1)
  have ds : deriv (slope D) 0=1/2 := by
    rw [slopeFn]
    have D0 : HasDerivAt slopeModel _ 0 := ((Real.hasDerivAt_sin 0).div_const 2).const_add 1
    simpa only [Real.cos_zero] using D0.deriv
  have hs : slope D 0=1 := by simp [slopeFn,slopeModel]
  obtain ⟨_,r,h,hh,sp⟩ := d 0
  refine ⟨D,?_,rfl,rfl,hs,ds,r,hh,h,sp,?_⟩
  · intro T t _
    obtain ⟨_,_,a,_,b⟩ := d (v*t)
    rw [b,a]; exact ⟨by simpa using (hasDerivAt_id t).const_mul v,by norm_num⟩
  · unfold kappa; rw [hs,ds,r,h,hh,sp]; dsimp [D,jetModel]; ring

/-- Representatives of the whole third-round normal form, including its
free transverse fifth-order term. The raw R3 extension agrees on its tube. -/
def movingMember (A b : ℝ → ℝ) (hA : R3.Good A) (hb : ContDiff ℝ ∞ b) : Data where
  s p := R3.sharp A p.1 p.2
  φ _ := 0
  ψ _ := 0
  B p := b p.1
  h p := R3.tilt A p.1 p.2
  smoothS := by have a := hA.1; unfold R3.sharp; fun_prop
  smoothPhi := contDiff_const
  smoothPsi := contDiff_const
  smoothB := hb.comp contDiff_fst
  smoothH := by have a := hA.1; unfold R3.tilt; fun_prop
  sheet := by simp [R3.sharp]
  slopeBounds := ⟨1/2,2,by norm_num,fun z => by
    have d := (((hasDerivAt_id (0:ℝ)).const_mul (A z)).const_add 2).add
      (((hasDerivAt_id (0:ℝ)).const_mul (A z)).pow 2)
    have h : HasDerivAt (fun r => R3.sharp A r z) _ 0 := d
    rw [h.deriv]; simpa only [id_eq,mul_zero,zero_pow (by decide : (2-1:ℕ)≠0),zero_mul,mul_one,add_zero] using! (show 1/2 ≤ A z ∧ A z ≤ 2 from ⟨(hA.2 z).1,(hA.2 z).2.1⟩)⟩

theorem moving_inclusion {A : ℝ → ℝ} (hA : R3.Good A) (D : R3.Extension.Data A)
    (ε x r z : ℝ) (hx : |x|<D.radius) (hr : |r|<D.radius) :
    R3.Extension.rawLoss D ε x r z =
    loss (movingMember A D.b hA D.smoothB) ε x r z := by
  unfold R3.Extension.rawLoss
  rw [D.form x r z hx hr,D.tiltForm r z hr]; simp [loss,movingMember]

theorem sliding_member (ε x r z : ℝ) :
    loss (movingMember _ (fun _ => 0) R3.good_one contDiff_const) ε x r z =
      Sliding.loss ε x r z := by
  simp [loss,movingMember,R3.sharp,R3.tilt,Sliding.loss,Sliding.s]

def confMember : Data where
  s p := 2+p.1+p.1^2
  φ _ := 0
  ψ _ := 0
  B _ := 0
  h p := -(2+p.1+p.1^2)
  smoothS := by fun_prop
  smoothPhi := contDiff_const
  smoothPsi := contDiff_const
  smoothB := contDiff_const
  smoothH := by fun_prop
  sheet := by simp
  slopeBounds := ⟨1,1,by norm_num,fun _ => by
    have h := ((hasDerivAt_id (0:ℝ)).const_add 2).add ((hasDerivAt_id (0:ℝ)).pow 2)
    have d : HasDerivAt (fun r : ℝ => 2+r+r^2) _ 0 := h
    rw [d.deriv]; norm_num⟩

theorem confinement_member (ε x r z : ℝ) :
    loss confMember ε x r z=Confinement.loss ε x r := by
  simp [loss,confMember,Confinement.loss,Confinement.g,Confinement.h,Confinement.s]; ring

theorem named_signs :
    (∃ D : Data, normalH D 0 < 0 ∧ kappa D 0 < 0) ∧
    (∃ D : Data, normalH D 0 < 0 ∧ 0 < kappa D 0) := by
  obtain ⟨D,_,_,_,_,_,_,_,hc,_,h⟩ := free_jets 3 0 0 0 0
  obtain ⟨P,_,_,_,_,_,_,_,hp,_,p⟩ := free_jets 0 0 0 0 0
  exact ⟨⟨D,by rw [hc]; norm_num,by rw [h]; norm_num⟩,
    ⟨P,by rw [hp]; norm_num,by rw [p]; norm_num⟩⟩

end EoS.R4

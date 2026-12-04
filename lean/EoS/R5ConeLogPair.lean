module
public import EoS.R5ConeMomentumStep
public import EoS.R5ConeLogFields

/- Goal: read off the two-step log amplitude in physical, unnormalized
momentum coordinates on the actual orbit. Progress: control the changes
in all intermediate phase coefficients. Next: use the paired action law. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone
open Flat (Vec Pt)
open Set Critical
variable {m q : ℕ}

theorem log_pair {mode : FiberBound} (D : Cone.Data m q) (adm : AdmissibleFor mode D.flat D.remainder)
    {S : Set (Vec m)} (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A B : ℝ} (hA : 1 ≤ A) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ δ (p : Pt m q) k, 0<δ → δ≤μ →
      ‖Flat.perp D.flat p.1 p.2‖ ≤ B*δ^2 →
      let z (j : ℕ) := (step D (δ^2))^[j] p
      (∀ j ≤ k+2, (z j).1 ∈ S ∧ ‖(z j).2‖ ≤ A*δ ∧ |D.flat.s (z j).1-2| ≤ A*δ) →
      1/A ≤ |phaseAmplitude D.flat δ (z k)| → 1/A ≤ |phaseAmplitude D.flat δ (z (k+1))| →
      let y := (z k).1
      let g := Robust.b (reference D) y
      let a := Robust.slope (reference D) y
      let X (j : ℕ) := phaseValue D.flat δ (z j)
      let l := Real.log (X k)
      let Q := Real.exp (2*l)
      let u := phaseSharp D.flat δ y
      X k ≠ 0 ∧ X (k+2) ≠ 0 ∧
        |Real.log (X (k+2))-l-2*δ*u-δ^2*
          ((g-a^2*Q/2)-u^2+2*logCubic D.flat y*Q+2*logConstant D.flat y)| ≤
            C*(δ^3+δ^2*(1-D.flat.gap)^k) := by
  have a0 : 0 ≤ A := by linarith
  obtain ⟨L,μ,hL,hμ,law⟩ := phase_prefix D adm hs sub (B:=B) hA
  obtain ⟨J,c,hJ,hc,move⟩ := momentum_step D adm hs sub (B:=B) a0
  obtain ⟨M,hM,box⟩ := phase_box D.flat hs sub a0
  obtain ⟨G,hG,fields⟩ := log_fields_bounds D.flat hs sub
  let V := 3*G*J+M^2*G*J+G*J+A*J
  have vg : 0<V := by dsimp [V]; positivity
  let C := 2*L+J+V
  refine ⟨C,min 1 (min μ c),by dsimp [C]; positivity,by positivity,?_⟩
  intro δ p k dp dt entry z path lo lo1 y g a X l Q u
  obtain ⟨d1,du⟩ := le_min_iff.mp dt
  obtain ⟨dμ,dc⟩ := le_min_iff.mp du
  have first (j : ℕ) (hj : j ≤ k+1) := path j (hj.trans (by omega))
  let v (i : ℕ) := phaseSharp D.flat δ (z i).1
  let I (i : ℕ) := (X i)^2
  let raw (i : ℕ) := inner ℝ (D.flat.v (z i).1) (z i).2
  let q (i : ℕ) := logCubic D.flat (z i).1
  let d (i : ℕ) := logConstant D.flat (z i).1
  let θ (i : ℕ) := (1-D.flat.gap)^i
  let f (i : ℕ) := q i*I i+d i-(v i)^2/2
  obtain ⟨h0,l0⟩ := law δ p k dp dμ entry first lo
  obtain ⟨h1,l1⟩ := law δ p (k+1) dp dμ entry path lo1
  have z0 : X k ≠ 0 := by intro n; change X k*_ < 0 at h0; rw [n,zero_mul] at h0; exact lt_irrefl _ h0
  have z1 : X (k+1) ≠ 0 := by intro n; change X (k+1)*_ < 0 at h1; rw [n,zero_mul] at h1; exact lt_irrefl _ h1
  have z2 : X (k+2) ≠ 0 := by
    intro n
    change X (k+1)*(_*X (k+2)) < 0 at h1
    rw [n,mul_zero,mul_zero] at h1; exact lt_irrefl _ h1
  have qi : Q=I k := R4.Action.exp_log_sq z0
  have eq0 : Real.exp (2*Real.log (X k))=I k := qi
  have eq1 : Real.exp (2*Real.log (X (k+1)))=I (k+1) := R4.Action.exp_log_sq z1
  rw [add_assoc (_ * Real.exp _) (linearTilt D.flat _) _] at l0 l1
  change |Real.log (X (k+1))-Real.log (X k)-δ*v k-δ^2*(q k*Real.exp (2*Real.log (X k))+
    d k-(v k)^2/2)| ≤ _ at l0
  change |Real.log (X (k+2))-Real.log (X (k+1))-δ*v (k+1)-δ^2*(q (k+1)*Real.exp (2*Real.log (X (k+1)))+
    d (k+1)-(v (k+1))^2/2)| ≤ _ at l1
  rw [eq0] at l0
  rw [eq1] at l1
  let r (i : ℕ) := Real.log (X (i+1))-Real.log (X i)-δ*v i-δ^2*f i
  change |r k| ≤ L*(δ^3+δ^2*θ k) at l0
  change |r (k+1)| ≤ L*(δ^3+δ^2*θ (k+1)) at l1
  obtain ⟨dy,dv,b0,sq,mom⟩ := move δ p k dp dc entry first
  obtain ⟨_,_,b1,_,_⟩ := move δ p (k+1) dp dc entry path
  have diffI : |I (k+1)-I k| ≤ 3*J*δ := by
    have e : δ^2*(I (k+1)-I k)=((raw k)^2-δ^2*I k)+((raw (k+1))^2-(raw k)^2)-((raw (k+1))^2-δ^2*I (k+1)) := by ring
    have tr := (abs_sub (((raw k)^2-δ^2*I k)+((raw (k+1))^2-(raw k)^2))
      ((raw (k+1))^2-δ^2*I (k+1))).trans (add_le_add (abs_add_le ..) le_rfl)
    rw [←e,abs_mul,abs_of_nonneg (sq_nonneg δ)] at tr
    apply le_of_mul_le_mul_left (a:=δ^2) _ (sq_pos_of_pos dp)
    nlinarith only [tr,b0,b1,sq]
  have hk := Nat.le_succ k
  obtain ⟨yy,nx,sharp⟩ := first k hk
  obtain ⟨zz,nn,sn⟩ := first (k+1) le_rfl
  obtain ⟨xb,ub⟩ := box δ (z k) dp d1 yy nx sharp
  have unb := (box δ (z (k+1)) dp d1 zz nn sn).2
  have ib : |I k| ≤ M^2 := by rw [abs_of_nonneg (sq_nonneg _)]; simpa [I,X] using pow_le_pow_left₀ (abs_nonneg _) xb 2
  obtain ⟨cq,_,_⟩ := fields (z (k+1)).1 zz
  obtain ⟨dq,dd⟩ := (fields y yy).2.2 (z (k+1)).1 zz
  have dg : G*‖(z (k+1)).1-y‖ ≤ G*J*δ :=
    (mul_le_mul_of_nonneg_left dy (by linarith : 0 ≤ G)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right d1 (show 0≤G*J*δ by positivity)])
  have sqvel : |(v (k+1))^2-(v k)^2| ≤ J*δ*(2*A) := by
    rw [sq_sub_sq,abs_mul,mul_comm (|v (k+1)+v k|)]
    exact mul_le_mul dv ((abs_add_le ..).trans (by linarith only [ub,unb])) (abs_nonneg _) (by positivity)
  have fmove : |f (k+1)-f k| ≤ V*δ := by
    have rep : f (k+1)-f k = (q (k+1)*(I (k+1)-I k)+(q (k+1)-q k)*I k)+
      (d (k+1)-d k)-((v (k+1))^2-(v k)^2)/2 := by dsimp [f]; ring
    rw [rep]
    apply (abs_sub ..).trans
    apply (add_le_add (abs_add_le ..) le_rfl).trans
    apply (add_le_add (add_le_add (abs_add_le ..) le_rfl) le_rfl).trans
    rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have t1 := mul_le_mul cq diffI (abs_nonneg _) (by linarith : 0≤G)
    have t2 := mul_le_mul (dq.trans dg) ib (abs_nonneg _) (by positivity)
    dsimp only [V]
    nlinarith only [t1,t2,dd.trans dg,sqvel]
  let dr := v (k+1)-v k-δ*(g-a^2*I k/2)
  change |dr| ≤ J*δ^2 at mom
  have scale1 : |δ*dr| ≤ δ*(J*δ^2) := by rw [abs_mul,abs_of_pos dp]; exact mul_le_mul_of_nonneg_left mom dp.le
  have scale2 : |δ^2*(f (k+1)-f k)| ≤ δ^2*(V*δ) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg δ)]; exact mul_le_mul_of_nonneg_left fmove (sq_nonneg _)
  have θ0 : 0 ≤ θ k := pow_nonneg (sub_nonneg.mpr D.flat.gap_le_one) _
  have decay : θ (k+1) ≤ θ k := by
    change (1-D.flat.gap)^(k+1) ≤ (1-D.flat.gap)^k
    rw [pow_succ]
    nlinarith only [mul_nonneg θ0 D.flat.gap_pos.le]
  have l1' := l1.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left decay (sq_nonneg δ))) (by linarith : 0≤L))
  refine ⟨z0,z2,?_⟩
  rw [qi]
  change |Real.log (X (k+2))-Real.log (X k)-2*δ*v k-δ^2*((g-a^2*I k/2)-(v k)^2+
    2*q k*I k+2*d k)| ≤ _
  rw [show Real.log (X (k+2))-Real.log (X k)-2*δ*v k-δ^2*((g-a^2*I k/2)-(v k)^2+
    2*q k*I k+2*d k)=r k+r (k+1)+δ*dr+δ^2*(f (k+1)-f k) by dsimp only [r,dr,f]; ring]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) scale2).trans
  apply (add_le_add (add_le_add (abs_add_le ..) scale1) le_rfl).trans
  dsimp only [C]
  nlinarith only [l0,l1',mul_nonneg (add_nonneg hJ.le vg.le) (mul_nonneg (sq_nonneg δ) θ0)]

#print axioms log_pair
end EoS.R5.Cone

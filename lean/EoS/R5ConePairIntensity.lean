module
public import EoS.R5ConePhasePrefix

/- Goal: replace the true pair of squared critical amplitudes in the
momentum kick by corrected phase intensity. Progress: cancel the odd
quadratic and center terms uniformly. Next: use the paired tangent law. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Critical
open Flat (Vec Pt)
open Set CriticalLog
variable {m q : ℕ}

private def squareResidual (z : ℝ × (Fin 7 → ℝ)) :=
  let t := z.1
  let v := z.2
  let x := v 0
  let p := v 1
  let A := v 2
  let B := v 3
  let D := v 4
  let β := v 5
  let r := v 6
  let c := quadraticChange t p A
  let d := β-p*x+A*x^2
  let g := A*(2*x*β+t*β^2)+B*(x+t*β)^3+D*(x+t*β)+r
  β^2+(d+t*g)^2-2*x*g-3*A*p*x^3-2*c^2*x^4-4*p*c*x^3-2*t*p*c^2*x^4

/-- Scalar normal form, including an arbitrary order-three error in the
unscaled next amplitude. Neither amplitude needs a positive lower bound. -/
theorem square_pair (K : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t x y p A B D β, 0<t → t≤1 → |x|≤K → |p|≤K →
      |A|≤K → |B|≤K → |D|≤K → |β|≤K →
      let raw := t*x+t^2*β
      let m := mult t p
      |y-(m*raw+A*raw^2+B*raw^3+t^2*((1-m)*β+D*raw))| ≤ K*t^3 →
      let X := changed t (quadraticChange t p A) x
      |raw^2+y^2-2*t^2*(1+t*p)*X^2| ≤ C*t^4 := by
  let S := Icc (0:ℝ) 1 ×ˢ Set.pi (univ : Set (Fin 7)) (fun _ => Icc (-K) K)
  have hc : Continuous squareResidual := by unfold squareResidual quadraticChange; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_univ_pi (fun _ : Fin 7 => isCompact_Icc))).bddAbove_image
    (hc.abs.continuousOn : ContinuousOn _ S)
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro t x y p A B D β ht h1 hx hp ha hb hd hβ raw m err X
  let ideal := m*raw+A*raw^2+B*raw^3+t^2*((1-m)*β+D*raw)
  let r := (y-ideal)/t^3
  have b : |r| ≤ K := by
    dsimp [r]; rw [abs_div,abs_of_pos (pow_pos ht 3),div_le_iff₀ (pow_pos ht 3)]; exact err
  let v : Fin 7 → ℝ := ![x,p,A,B,D,β,r]
  have member : (t,v) ∈ S := by
    refine ⟨⟨ht.le,h1⟩,?_⟩
    intro i _
    apply abs_le.mp
    fin_cases i <;> first | exact hx | exact hp | exact ha | exact hb | exact hd | exact hβ | exact b
  have e := (hC (mem_image_of_mem _ member)).trans (le_max_right 1 C)
  have yeq : y = ideal+t^3*r := by dsimp [r]; field_simp [ht.ne']; ring
  have identity : raw^2+y^2-2*t^2*(1+t*p)*X^2 = t^4*squareResidual (t,v) := by
    rw [yeq]
    dsimp [squareResidual,v,ideal,raw,m,mult,X,changed,quadraticChange]
    ring
  rw [identity,abs_mul,abs_of_nonneg (pow_nonneg ht.le 4),mul_comm]
  exact mul_le_mul_of_nonneg_right e (pow_nonneg ht.le 4)

/-- The measured squared impulses of a true pair equal the corrected
intensity at the first state, including the first fast momentum correction.
The formula extends through a zero of the critical amplitude. -/
theorem intensity_prefix {mode : FiberBound} (D : Cone.Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A B : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 1 ≤ C ∧ 0 < μ ∧ ∀ δ (p : Pt m q) k, 0 < δ → δ ≤ μ →
      ‖Flat.perp D.flat p.1 p.2‖ ≤ B*δ^2 →
      let z (j : ℕ) := (step D (δ^2))^[j] p
      (∀ j ≤ k+1, (z j).1 ∈ S ∧ ‖(z j).2‖ ≤ A*δ ∧ |D.flat.s (z j).1-2| ≤ A*δ) →
      let a (j : ℕ) := inner ℝ (D.flat.v (z j).1) (z j).2
      let X := phaseValue D.flat δ (z k)
      let u := phaseSharp D.flat δ (z k).1
      |(a k)^2+(a (k+1))^2-2*δ^2*(1+δ*u)*X^2| ≤ C*δ^4 := by
  obtain ⟨J,c,hJ,hc,crit⟩ := critical_prefix D adm hs sub (B:=B) hA
  obtain ⟨F,hF,fields⟩ := signed_field_bounds D.flat hs sub
  obtain ⟨sq,st⟩ := even_phase_fields D.flat
  obtain ⟨U,hU⟩ := hs.bddAbove_image ((sq.continuousOn.mono sub).abs)
  obtain ⟨W,hW⟩ := hs.bddAbove_image ((st.continuousOn.mono sub).abs)
  let K := max (A+F) (max (2*J) (max (4*U) W))
  have afK : A+F ≤ K := le_max_left ..
  have fK : F ≤ K := (le_add_of_nonneg_left hA).trans afK
  have aK : A ≤ K := (le_add_of_nonneg_right (by linarith : 0 ≤ F)).trans afK
  have jK : 2*J ≤ K := (le_max_left ..).trans (le_max_right ..)
  have uK : 4*U ≤ K := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have wK : W ≤ K := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨L,hL,law⟩ := square_pair K
  refine ⟨L,min 1 c,hL,lt_min one_pos hc,?_⟩
  intro δ p k hd ht entry z path a X u
  obtain ⟨d1,dc⟩ := le_min_iff.mp ht
  let y := (z k).1
  let η := orientation D.flat y (z (k+1)).1
  let β := phaseCenter D.flat y
  let x := phaseAmplitude D.flat δ (z k)
  have hk := Nat.le_succ k
  obtain ⟨yy,nx,sharp⟩ := path k hk
  have rawEq : δ*x+δ^2*β=a k := by dsimp [x,phaseAmplitude,β,a,y]; field_simp [hd.ne']; ring
  have meq : mult δ u = 1-D.flat.s y := by dsimp [mult,u,phaseSharp,y]; field_simp [hd.ne']; ring
  have sy : 0 < D.flat.s y := by linarith [D.flat.top_sep y (sub yy),D.flat.gap_le_one]
  have beq : (1-mult δ u)*β = -tilt D.flat y := by
    rw [meq]
    dsimp [β,phaseCenter]
    field_simp [sy.ne']
    ring
  have rawbound : |a k| ≤ A*δ := (abs_real_inner_le_norm ..).trans
    (by simpa [D.flat.unit (z k).1 (sub yy)] using nx)
  have xb : |x| ≤ K := by
    apply (abs_sub ..).trans
    rw [abs_div,abs_of_pos hd,abs_mul,abs_of_pos hd]
    apply (add_le_add ((div_le_iff₀ hd).mpr rawbound) _).trans afK
    simpa using mul_le_mul d1 (fields y yy).2.2 (abs_nonneg _) zero_le_one
  have ub : |u| ≤ K := by
    rw [show u=(D.flat.s y-2)/δ from rfl,abs_div,abs_of_pos hd]
    exact ((div_le_iff₀ hd).mpr sharp).trans aK
  have bb : |-4*Flat.psiEff D.flat y| ≤ K := by
    rw [abs_mul]
    norm_num
    exact (mul_le_mul_of_nonneg_left (hU (mem_image_of_mem _ yy)) (by norm_num : (0:ℝ) ≤ 4)).trans uK
  have dbound : |-linearTilt D.flat y| ≤ K := by
    rw [abs_neg]
    exact (hW (mem_image_of_mem _ yy)).trans wK
  have result := law δ x (η*a (k+1)) u (-3*Flat.phi D.flat y) (-4*Flat.psiEff D.flat y)
    (-linearTilt D.flat y) β hd d1 xb ub ((fields y yy).2.1.trans fK) bb dbound ((fields y yy).2.2.trans fK)
  dsimp only at result
  rw [rawEq,beq,meq] at result
  have θ1 : (1-D.flat.gap)^k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr D.flat.gap_le_one) (by linarith [D.flat.gap_pos])
  have rem := crit δ p k hd dc entry path
  have res : J*(δ^4+(1-D.flat.gap)^k*δ^3) ≤ K*δ^3 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right jK (pow_nonneg hd.le 3))
    nlinarith only [mul_le_mul_of_nonneg_right d1 (show 0 ≤ J*δ^3 by positivity),
      mul_le_mul_of_nonneg_right θ1 (show 0 ≤ J*δ^3 by positivity)]
  have eta : (η*a (k+1))^2 = (a (k+1))^2 := by dsimp only [η,orientation]; split_ifs <;> ring
  rw [eta] at result
  apply result
  refine Eq.trans_le (congrArg abs ?_) (rem.trans res)
  change η*a (k+1)-_=η*a (k+1)-_
  ring
#print axioms square_pair
#print axioms intensity_prefix
end EoS.R5.Cone.Critical

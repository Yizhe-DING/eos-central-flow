module
public import EoS.R5ConePhaseCoefficients
public import EoS.R5ConePhaseFields
public import EoS.R5ConeCriticalPrefix

/- Goal: apply the physical log phase expansion to the actual cone orbit.
Progress: keep the geometric entrance layer and arbitrary eigenvector sign.
Next: pair the recurrence with the sharpness expansion for the action. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Critical
open Flat (Vec Pt)
open Set CriticalLog
variable {m q : ℕ}

def phaseAmplitude (D : Flat.Data m q) (δ : ℝ) (z : Pt m q) :=
  inner ℝ (D.v z.1) z.2/δ-δ*phaseCenter D z.1

def phaseValue (D : Flat.Data m q) (δ : ℝ) (z : Pt m q) :=
  changed δ (phaseQuadratic D δ z.1) (phaseAmplitude D δ z)

theorem phase_prefix {mode : FiberBound} (D : Cone.Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A B : ℝ} (hA : 1 ≤ A) :
    ∃ C μ : ℝ, 1 ≤ C ∧ 0 < μ ∧ ∀ δ (p : Pt m q) k, 0 < δ → δ ≤ μ →
      ‖Flat.perp D.flat p.1 p.2‖ ≤ B*δ^2 →
      let z (j : ℕ) := (step D (δ^2))^[j] p
      (∀ j ≤ k+1, (z j).1 ∈ S ∧ ‖(z j).2‖ ≤ A*δ ∧ |D.flat.s (z j).1-2| ≤ A*δ) →
      1/A ≤ |phaseAmplitude D.flat δ (z k)| →
      let y := (z k).1
      let η := orientation D.flat y (z (k+1)).1
      let X := phaseValue D.flat δ (z k)
      let Y := phaseValue D.flat δ (z (k+1))
      let u := phaseSharp D.flat δ y
      let a := Flat.phi D.flat y
      X*(η*Y) < 0 ∧ |Real.log Y-Real.log X-δ*u-δ^2*
        ((4*Flat.psiEff D.flat y-9*a^2)*Real.exp (2*Real.log X) +
         linearTilt D.flat y + 6*a*phaseCenter D.flat y-u^2/2)| ≤
        C*(δ^3+δ^2*(1-D.flat.gap)^k) := by
  have a0 : 0 ≤ A := by linarith
  obtain ⟨H,μ,_,hH,hμ,slab⟩ := actual_stable_prefix D adm hs sub (B:=B) a0
  let R := max A H
  have aR : A ≤ R := le_max_left ..
  obtain ⟨V,b,hV,hb,coef⟩ := phase_coefficient_step D adm hs sub (a0.trans aR)
  obtain ⟨J,c,hJ,hc,crit⟩ := critical_prefix D adm hs sub (B:=B) a0
  obtain ⟨F,hF,fields⟩ := signed_field_bounds D.flat hs sub
  obtain ⟨sq,st⟩ := even_phase_fields D.flat
  obtain ⟨U,hU⟩ := hs.bddAbove_image ((sq.continuousOn.mono sub).abs)
  obtain ⟨W,hW⟩ := hs.bddAbove_image ((st.continuousOn.mono sub).abs)
  let K := max (max (A+F) V) (max J (max (4*U) W))
  have afK : A+F ≤ K := (le_max_left ..).trans (le_max_left ..)
  have fK : F ≤ K := (le_add_of_nonneg_left a0).trans afK
  have aK : A ≤ K := (le_add_of_nonneg_right (by linarith : 0 ≤ F)).trans afK
  have vK : V ≤ K := (le_max_right ..).trans (le_max_left ..)
  have jK : J ≤ K := (le_max_left ..).trans (le_max_right ..)
  have uK : 4*U ≤ K := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have wK : W ≤ K := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨L,hL,law⟩ := physical_phase (hA.trans aK)
  refine ⟨L,min (min μ b) (min c (min 1 (1/L))),hL,by positivity,?_⟩
  intro δ p k hd ht entry z path lo y η X Y u a
  obtain ⟨left,right⟩ := le_min_iff.mp ht
  obtain ⟨dμ,db⟩ := le_min_iff.mp left
  obtain ⟨dc,dt⟩ := le_min_iff.mp right
  obtain ⟨d1,dL⟩ := le_min_iff.mp dt
  have hk := Nat.le_succ k
  let t := z (k+1)
  have yy : y ∈ S := (path k hk).1
  have zz : t.1 ∈ S := (path (k+1) le_rfl).1
  have eqn : t = step D (δ^2) (z k) := Function.iterate_succ_apply' ..
  have wx := slab δ p k hd.le dμ entry (fun j hj => ⟨(path j (hj.le.trans hk)).1,(path j (hj.le.trans hk)).2.1⟩)
  have co := coef δ y (z k).2 hd db yy ((path k hk).2.1.trans
    (mul_le_mul_of_nonneg_right aR hd.le)) (wx.trans (mul_le_mul_of_nonneg_right
    (show H ≤ R from le_max_right ..) (sq_nonneg δ)))
  change (step D (δ^2) (z k)).1 ∈ S → _ at co
  rw [← eqn] at co
  obtain ⟨βmove,cmove⟩ := co zz ((path (k+1) le_rfl).2.2.trans (mul_le_mul_of_nonneg_right aR hd.le))
  let raw := inner ℝ (D.flat.v y) (z k).2
  let nxt := inner ℝ (D.flat.v t.1) t.2
  let x := phaseAmplitude D.flat δ (z k)
  let β := phaseCenter D.flat y
  let θ := (1-D.flat.gap)^k
  have rawEq : δ*x+δ^2*β=raw := by dsimp [x,phaseAmplitude,β,raw,y]; field_simp [hd.ne']; ring
  have meq : mult δ u = 1-D.flat.s y := by dsimp [mult,u,phaseSharp]; field_simp [hd.ne']; ring
  have sy : 0 < D.flat.s y := by linarith [D.flat.top_sep y (sub yy),D.flat.gap_le_one]
  have beq : (1-mult δ u)*β = -tilt D.flat y := by
    rw [meq]
    dsimp [β,phaseCenter]
    field_simp [sy.ne']
    ring
  have rem := crit δ p k hd dc entry path
  have rawbound : |raw| ≤ A*δ := (abs_real_inner_le_norm ..).trans
    (by simpa [D.flat.unit y (sub yy)] using (path k hk).2.1)
  have xb : |x| ≤ K := by
    apply (abs_sub ..).trans
    rw [abs_div,abs_of_pos hd,abs_mul,abs_of_pos hd]
    apply (add_le_add ((div_le_iff₀ hd).mpr rawbound) _).trans afK
    simpa using mul_le_mul d1 (fields y yy).2.2 (abs_nonneg _) zero_le_one
  have ub : |u| ≤ K := by
    rw [show u=(D.flat.s y-2)/δ from rfl,abs_div,abs_of_pos hd]
    exact ((div_le_iff₀ hd).mpr (path k hk).2.2).trans aK
  have bb : |-4*Flat.psiEff D.flat y| ≤ K := by
    rw [abs_mul]
    norm_num
    exact (mul_le_mul_of_nonneg_left (hU (mem_image_of_mem _ yy)) (by norm_num : (0:ℝ) ≤ 4)).trans uK
  have dbound : |-linearTilt D.flat y| ≤ K := by
    rw [abs_neg]
    exact (hW (mem_image_of_mem _ yy)).trans wK
  have θ0 : 0 ≤ θ := pow_nonneg (sub_nonneg.mpr D.flat.gap_le_one) _
  have θ1 : θ ≤ 1 := pow_le_one₀ (sub_nonneg.mpr D.flat.gap_le_one) (by linarith [D.flat.gap_pos])
  have result := law δ θ x (η*nxt) u (-3*a) (-4*Flat.psiEff D.flat y) (-linearTilt D.flat y)
    β (η*phaseCenter D.flat t.1) (η*phaseQuadratic D.flat δ t.1) hd dL θ0 θ1
    ((one_div_le_one_div_of_le (by linarith : 0 < A) aK).trans lo) xb ub
    ((fields y yy).2.1.trans fK) bb dbound ((fields y yy).2.2.trans fK)
    (βmove.trans (mul_le_mul_of_nonneg_right vK (sq_nonneg δ)))
    (cmove.trans (mul_le_mul_of_nonneg_right vK (sq_nonneg δ)))
  dsimp only at result
  rw [rawEq,beq,meq] at result
  have err : |η*nxt-((1-D.flat.s y)*raw+-3*a*raw^2+-4*Flat.psiEff D.flat y*raw^3+
      δ^2*(-tilt D.flat y + -linearTilt D.flat y*raw))| ≤ K*(δ^4+δ^3*θ) := by
    change |η*nxt-((1-D.flat.s y)*raw-3*a*raw^2-4*Flat.psiEff D.flat y*raw^3-
      δ^2*tilt D.flat y-δ^2*raw*linearTilt D.flat y)| ≤ J*(δ^4+θ*δ^3) at rem
    convert rem.trans (mul_le_mul_of_nonneg_right jK (show 0 ≤ δ^4+θ*δ^3 by positivity)) using 1 <;> ring_nf
  obtain ⟨flip,est⟩ := result err
  have Yeq : changed δ (η*phaseQuadratic D.flat δ t.1) (η*nxt/δ-δ*(η*phaseCenter D.flat t.1))=η*Y := by
    change changed δ (η*phaseQuadratic D.flat δ t.1) (η*nxt/δ-δ*(η*phaseCenter D.flat t.1))=
      η*changed δ (phaseQuadratic D.flat δ t.1) (nxt/δ-δ*phaseCenter D.flat t.1)
    dsimp [changed,η,orientation]
    split_ifs <;> ring
  rw [Yeq] at flip est
  have logEq : Real.log (η*Y)=Real.log Y := by
    dsimp only [η,orientation]
    split_ifs <;> simp
  rw [logEq] at est
  refine ⟨flip,?_⟩
  change |Real.log Y-Real.log X-δ*u-δ^2*
    (-(-4*Flat.psiEff D.flat y+(-3*a)^2)*Real.exp (2*Real.log X)-(-linearTilt D.flat y)-
      2*(-3*a)*phaseCenter D.flat y-u^2/2)| ≤ L*(δ^3+δ^2*θ) at est
  convert est using 1
  ring_nf

#print axioms phase_prefix
end EoS.R5.Cone.Critical

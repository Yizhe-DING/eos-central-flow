module
public import EoS.R5ConeActionObservation

/-! Goal: initialize the odd action subsequence from a general stable
entrance. Progress: physical one-step observation. Next: use both seeds in
the variable-gain action recurrence. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Confinement
open Flat (Vec Pt)
open Set
variable {m q : ℕ}

theorem first_action_step {mode : FiberBound} (D : Data m q) (adm : AdmissibleFor mode D.flat D.remainder)
    {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ regular D) {A B : ℝ} (hA : 1≤A) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ δ (p : Pt m q), 0<δ → δ≤μ →
      ‖Flat.perp D.flat p.1 p.2‖≤B*δ^2 → PhaseBox D K A δ p →
      let z := step D (δ^2) p
      PhaseBox D K A δ z → |action D (δ^2) z-action D (δ^2) p|≤C*δ := by
  have safe : K ⊆ D.flat.openSet := fun _ h => (sub h).1
  have A0 : 0≤A := by linarith
  obtain ⟨S,u,bs,hS,hu,stable⟩ := actual_stable_prefix D adm hk safe (B:=B) A0
  let R := max A S
  have ar : A≤R := le_max_left ..
  obtain ⟨C,c,hC,hc,motion⟩ := rough_displacement D adm hk safe (A0.trans ar)
  obtain ⟨F,hF,gap⟩ := amplitude_norm D.flat hk safe
  obtain ⟨J,lip,_,_,_⟩ := Covariance.coefficient_bounds D hk safe
  obtain ⟨L,_,_,observe⟩ := observation_bounds D hk sub hA
  let N := C+2*(F+S)+(J:ℝ)*C
  have jc : 0≤(J:ℝ)*C := mul_nonneg J.coe_nonneg hC.le
  have big : C≤N ∧ C+2*(F+S)≤N ∧ (J:ℝ)*C≤N := by
    dsimp [N]; split_ands <;> linarith
  have np : 0<N := hC.trans_le big.1
  refine ⟨1+(L:ℝ)*N,min 1 (min u c),by positivity,by positivity,?_⟩
  intro δ p hd small entry bp z bz
  obtain ⟨d1,du,dc⟩ := le_min_iff.mp small |>.imp_right le_min_iff.mp
  have sq := sq_nonneg δ
  have d2 : δ^2≤δ := by nlinarith only [mul_le_mul_of_nonneg_left d1 hd.le]
  have sp := entry.trans (mul_le_mul_of_nonneg_right bs sq)
  have st : ‖Flat.perp D.flat z.1 z.2‖≤S*δ^2 := by
    have := stable δ p 1 hd.le du entry (fun j hj => by
      have j0 : j=0 := by omega
      simpa [j0] using (show p.1∈K ∧ ‖p.2‖≤A*δ from ⟨bp.1,bp.2.1⟩))
    simpa [z] using this
  have step := motion δ p.1 p.2 hd dc bp.1 (bp.2.1.trans (mul_le_mul_of_nonneg_right ar hd.le))
    (sp.trans (mul_le_mul_of_nonneg_right (le_max_right ..) sq)) (bp.2.2.1.trans (mul_le_mul_of_nonneg_right ar hd.le))
  change ‖z.1-p.1‖≤C*δ^2 ∧ |‖z.2‖-‖p.2‖|≤C*δ^2 at step
  have ap := abs_le.mp (gap (δ^2) p.1 p.2 sq bp.1)
  have az := abs_le.mp (gap (δ^2) z.1 z.2 sq bz.1)
  have diff : |Flat.amplitude D.flat (δ^2) z-Flat.amplitude D.flat (δ^2) p|≤(C+2*(F+S))*δ^2 := by
    have e := abs_le.mp step.2
    exact abs_le.mpr ⟨by linarith only [az.1,ap.2,e.1,sp,st],by linarith only [az.2,ap.1,e.2,sp,st]⟩
  have sharp := (lip.norm_sub_le bz.1 bp.1).trans (mul_le_mul_of_nonneg_left step.1 J.coe_nonneg)
  rw [Real.norm_eq_abs] at sharp
  have coords : ‖coordinates D δ z-coordinates D δ p‖ ≤ N*δ := by
    change max ‖z.1-p.1‖ (max |Flat.amplitude D.flat (δ^2) z/δ-Flat.amplitude D.flat (δ^2) p/δ|
      |(D.flat.s z.1-2)/δ-(D.flat.s p.1-2)/δ|) ≤ N*δ
    refine max_le (step.1.trans ((mul_le_mul_of_nonneg_left d2 hC.le).trans (mul_le_mul_of_nonneg_right big.1 hd.le))) (max_le ?_ ?_)
    · rw [←sub_div,abs_div,abs_of_pos hd]
      apply (div_le_iff₀ hd).mpr
      nlinarith only [diff,mul_le_mul_of_nonneg_right big.2.1 sq]
    · rw [←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hd]
      apply (div_le_iff₀ hd).mpr
      nlinarith only [sharp,mul_le_mul_of_nonneg_right big.2.2 sq]
  exact ((observe δ p hd d1 bp).2 z bz).trans
    ((mul_le_mul_of_nonneg_left coords L.coe_nonneg).trans (by nlinarith only [hd.le]))

#print axioms first_action_step
end EoS.R5.Cone.Confinement

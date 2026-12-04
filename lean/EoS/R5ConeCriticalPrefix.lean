module
public import EoS.R5ConeCriticalTransport
public import EoS.R5ConeSlavingOrbit

/- Target: put the actual critical component in the scalar normal form with
a summable stable entry error. Progress: full prefix, feed directly into
the paired phase estimate. Next: propagate its action and position box. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Critical
open Flat (Vec Pt)
open Set
variable {m q : ℕ}

/-- The true measured critical coordinate satisfies the quartic normal form
on a prefix in the scaled amplitude and sharpness box. The cubic error
from an arbitrary stable entrance is geometric in the actual step number. -/
theorem critical_prefix {mode : FiberBound} (D : Cone.Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A B : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ (p : Pt m q) k, 0 < δ → δ ≤ μ →
      ‖Flat.perp D.flat p.1 p.2‖ ≤ B*δ^2 →
      let z (j : ℕ) := (step D (δ^2))^[j] p
      let x (j : ℕ) := inner ℝ (D.flat.v (z j).1) (z j).2
      (∀ j ≤ k+1, (z j).1 ∈ S ∧ ‖(z j).2‖ ≤ A*δ ∧ |D.flat.s (z j).1-2| ≤ A*δ) →
      let y := (z k).1
      let η := orientation D.flat y (z (k+1)).1
      |η*x (k+1) - ((1-D.flat.s y)*x k - 3*Flat.phi D.flat y*(x k)^2 -
        4*Flat.psiEff D.flat y*(x k)^3 - δ^2*tilt D.flat y -
        δ^2*(x k)*linearTilt D.flat y)| ≤ C*(δ^4+(1-D.flat.gap)^k*δ^3) := by
  obtain ⟨H,μ,_,hH,hμ,slab⟩ := actual_stable_prefix D adm hs sub (B:=B) hA
  let R := max A H
  have hR : 0 ≤ R := hA.trans (le_max_left ..)
  obtain ⟨L,c,hL,hc,move⟩ := signed_cubic_step D adm hs sub hR
  obtain ⟨J,b,hJ,hb,memory⟩ := Slaving.actual_entry_layer D adm hs sub (B:=B) hA
  obtain ⟨N,hN⟩ := hs.bddAbove_image (((Slaving.cubicVector_smooth D.flat).continuousOn.mono sub).norm)
  let M := max 1 N
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨L+A*M*J,min μ (min c b),by positivity,by positivity,?_⟩
  intro δ p k hd ht entry
  dsimp only
  intro path
  let z (j : ℕ) := (step D (δ^2))^[j] p
  let x (j : ℕ) := inner ℝ (D.flat.v (z j).1) (z j).2
  have sc (j : ℕ) (hj : j ≤ k+1) : ‖Flat.perp D.flat (z j).1 (z j).2‖ ≤ R*δ^2 := by
    have e := slab δ p j hd.le (le_min_iff.mp ht).1 entry (fun i hi =>
      ⟨(path i (hi.le.trans hj)).1,(path i (hi.le.trans hj)).2.1⟩)
    exact e.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg δ))
  have nx (j : ℕ) (hj : j ≤ k+1) : ‖(z j).2‖ ≤ R*δ :=
    (path j hj).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hd.le)
  have hk := Nat.le_succ k
  let y := (z k).1
  let η := orientation D.flat y (z (k+1)).1
  let v := Flat.cubicVector D.flat y
  let e := Slaving.error D (δ^2) (z k)
  let U := (1-D.flat.s y)*x k-3*Flat.phi D.flat y*(x k)^2-
    4*Flat.psiEff D.flat y*(x k)^3-δ^2*tilt D.flat y-δ^2*x k*linearTilt D.flat y
  have eqn : z (k+1) = step D (δ^2) (z k) := Function.iterate_succ_apply' ..
  have yy : y ∈ S := (path k hk).1
  have main : |η*x (k+1)-(U-x k*inner ℝ v e)| ≤ L*δ^4 := by
    have s := move δ y (z k).2 hd (le_min_iff.mp (le_min_iff.mp ht).2).1 yy (nx k hk) (sc k hk)
      (eqn ▸ (path (k+1) le_rfl).1) (eqn ▸ nx (k+1) le_rfl) (eqn ▸ sc (k+1) le_rfl)
    dsimp only [η,x]
    rw [eqn]
    exact s
  have unit : ‖D.flat.v (z k).1‖ = 1 := D.flat.unit y (sub yy)
  have xbound : |x k| ≤ A*δ := (abs_real_inner_le_norm _ _).trans
    (by simpa [unit] using (path k hk).2.1)
  have vb : ‖v‖ ≤ M := (hN (mem_image_of_mem _ yy)).trans (le_max_right ..)
  let r := 1-D.flat.gap
  have hr : 0 ≤ r := sub_nonneg.mpr D.flat.gap_le_one
  let lin (j : ℕ) := Slaving.linear D.flat (z j).1
  let m := EntryLayer.memory lin (Slaving.error D (δ^2) p) k
  obtain ⟨hm,he⟩ := memory δ p k hd (le_min_iff.mp (le_min_iff.mp ht).2).2 entry
    (fun j hj => path j (hj.trans hk))
  have ee : ‖e‖ ≤ r^k*(J*δ^2)+J*δ^3 := by
    have tri := norm_add_le m (e-m)
    rw [add_sub_cancel] at tri
    exact tri.trans (add_le_add hm he)
  have se : |x k*inner ℝ v e| ≤ (A*δ)*(M*(r^k*(J*δ^2)+J*δ^3)) := by
    rw [abs_mul]
    exact mul_le_mul xbound ((abs_real_inner_le_norm ..).trans (mul_le_mul vb ee (norm_nonneg _) hM.le))
      (abs_nonneg _) (mul_nonneg hA hd.le)
  change |η*x (k+1)-U| ≤ _
  rw [show η*x (k+1)-U=(η*x (k+1)-(U-x k*inner ℝ v e))-x k*inner ℝ v e by ring]
  have rem := mul_nonneg (mul_nonneg hL.le (pow_nonneg hr k)) (pow_nonneg hd.le 3)
  apply (abs_sub ..).trans
  change _ ≤ (L+A*M*J)*(δ^4+r^k*δ^3)
  nlinarith only [main,se,rem]

#print axioms critical_prefix
end EoS.R5.Cone.Critical

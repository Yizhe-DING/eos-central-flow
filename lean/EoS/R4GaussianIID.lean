module

public import EoS.R4GaussianFinal
public import EoS.R4GaussianIIDStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss
open MeasureTheory ProbabilityTheory Set

private def sample (k : ℕ) (w : Stream) (i : Fin k) := w i

private theorem prefix_meas (k : ℕ) : Measurable (sample k) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (i:ℕ))

private theorem finite_prefix (k : ℕ) :
    (law k).map (sample k)=Measure.pi (fun _ : Fin k => gaussianReal 0 1) := by
  let γ := gaussianReal 0 1
  change _=Measure.pi (fun _ => γ)
  induction k with
  | zero =>
    rw [law,Measure.map_dirac' (prefix_meas 0),Measure.pi_of_empty _ (sample 0 (fun _ => 0))]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => γ) 0
    have m : MeasurePreserving (sample k) (law k) (Measure.pi (fun _ => γ)) := ⟨prefix_meas k,ih⟩
    have h := (MeasurePreserving.id γ).prod m
    have coord : e ∘ sample (k+1) ∘ prepend=Prod.map id (sample k) := by
      funext w
      apply Prod.ext
      · rfl
      · funext i
        change prepend w (↑((0:Fin (k+1)).succAbove i))=_
        simp [sample,prepend]
    apply (e.measurableEmbedding.map_injective)
    rw [mp.map_eq,law,Measure.map_map (prefix_meas _) prepend_meas,
      Measure.map_map e.measurable ((prefix_meas _).comp prepend_meas),coord]
    exact h.map_eq

private theorem path_prefix (D : Data) (ε ν : ℝ) (k : ℕ) (p : Point) {w v : Stream}
    (eq : ∀ i<k, w i=v i) : raw D ε ν k p w=raw D ε ν k p v := by
  induction k generalizing w v p with
  | zero => rfl
  | succ k ih =>
    simp only [raw,eq 0 (Nat.zero_lt_succ k)]
    exact ih _ (fun i hi => eq (i+1) (by omega))

private def extend {k : ℕ} (a : Fin k→ℝ) (i : ℕ) := if h : i<k then a ⟨i,h⟩ else 0

private theorem extend_meas (k : ℕ) : Measurable (extend (k:=k)) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases h : i<k
  · simpa [extend,h] using measurable_pi_apply (⟨i,h⟩ : Fin k) (X:=fun _ => ℝ)
  · simp [extend,h]

/-- The exit event looks only at the first k innovations. The finite and
countable product measures therefore give exactly the same probability. -/
theorem jointExit_iid (D : Data) {ε : ℝ} (he : 0<ε) (ν : ℝ) (Y : ℝ→ℝ) (E x η : ℝ) (k : ℕ) :
    NoiseR3.gaussianNoise (jointExit D ε ν Y E x η k)=law k (jointExit D ε ν Y E x η k) := by
  let B := jointExit D ε ν Y E x η k
  let P := extend (k:=k) ⁻¹' B
  have sq := Real.sq_sqrt he.le
  have hm : MeasurableSet B := by
    have H := measurable_shiftedExit D (Real.sqrt ε) ν Y E η 0 k ⟨x,0,Y 0⟩ (Real.sqrt_pos.mpr he)
    simpa [B,jointExit,shiftedExit,sq] using H
  have pm : MeasurableSet P := extend_meas k hm
  have ev : sample k ⁻¹' P=B := by
    ext w
    have ret (j : ℕ) (hj : j≤k) : raw D ε ν j ⟨x,0,Y 0⟩ (extend (sample k w))=raw D ε ν j ⟨x,0,Y 0⟩ w :=
      path_prefix D ε ν j _ (fun i hi => by simp [extend,sample,show i<k by omega])
    let F (j : ℕ) (p : Point) := p.x=0 ∨ η≤deviation D ε Y E ((j:ℝ)*ε) p
    change (∃ j≤k, F j (raw D ε ν j _ (extend (sample k w)))) ↔ ∃ j≤k, F j (raw D ε ν j _ w)
    exact ⟨fun ⟨j,hj,b⟩ => ⟨j,hj,ret j hj ▸ b⟩,fun ⟨j,hj,b⟩ => ⟨j,hj,(ret j hj).symm ▸ b⟩⟩
  have inf : NoiseR3.gaussianNoise.map (sample k)=Measure.pi (fun _ : Fin k => gaussianReal 0 1) := by
    change (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)).map (fun w (i : Fin k) => w i)=_
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,Measure.infinitePi_eq_pi]
  change NoiseR3.gaussianNoise B=law k B
  rw [←ev,←Measure.map_apply (prefix_meas k) pm,←Measure.map_apply (prefix_meas k) pm,
    inf,finite_prefix]

theorem gaussian_iid_law : GaussianIIDLaw := by
  intro D T Y hT sol M η hM hη
  obtain ⟨C,μ,c,m,law⟩ := gaussian_weak_law D T Y hT sol M η hM hη
  refine ⟨C,μ,c,m,?_⟩
  intro ε ν E x he he' hn hν E0 EM hx k hk
  rw [jointExit_iid D he]
  exact law ε ν E x he he' hn hν E0 EM hx k hk

example : type_of% gaussian_iid_law = GaussianIIDLaw := rfl
#print axioms gaussian_iid_law
end EoS.R4.Gauss

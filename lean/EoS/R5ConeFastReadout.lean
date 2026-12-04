module
public import EoS.R5ConeBoxReadout
public import EoS.R5ConeLogPair
public import EoS.R5ConeMomentumPair
public import EoS.R5ConeRawEndpoint

/- Goal: supply the fast two measured coordinates in the compact metric
pair law. Progress: express both true recursions in rawEndpoint variables.
Next: combine the two slow measurements on the same prefix. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric.Fields
open Cone Cone.Critical Confinement R3.Action R4.Action ConeAction.Pair Coordinates
open Flat (Vec Pt)
open Set
variable {m q : ℕ}

theorem fast_pair_prefix (D : Cone.Data m q) (adm : SplitAdmissible D.flat D.remainder)
    {S : Set (Vec m)} (hs : IsCompact S) (sub : S ⊆ regular D) {A B : ℝ} (hA : 1≤A) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ δ (p : Pt m q) k, 0<δ → δ≤μ →
      ‖Flat.perp D.flat p.1 p.2‖≤B*δ^2 →
      let z (j : ℕ) := (step D (δ^2))^[j] p
      (∀ j≤k+2, PhaseBox D S A δ (z j)) →
      let v := physicalRaw D δ (z k)
      let w := physicalRaw D δ (z (k+2))
      let e := rawEndpoint δ v (beta D (z k).1) 0
      let loss := C*(δ^3+δ^2*(1-D.flat.gap)^k)
      phaseValue D.flat δ (z k)≠0 ∧ |w .logAmp-e .logAmp|≤loss ∧ |w .momentum-e .momentum|≤loss := by
  have safe : S ⊆ D.flat.openSet := fun y hy => (sub hy).1
  obtain ⟨L,μ,hL,hμ,law⟩ := Cone.log_pair D adm hs safe (B:=B) hA
  obtain ⟨J,c,hJ,hc,mom⟩ := Cone.momentum_pair D adm hs safe (B:=B) (show 0≤A by linarith)
  refine ⟨max L J,min μ c,hL.trans_le (le_max_left ..),lt_min hμ hc,?_⟩
  intro δ p k dp dt entry z box v w e loss
  obtain ⟨dμ,dc⟩ := le_min_iff.mp dt
  have path (j : ℕ) (hj : j≤k+2) := And.intro (box j hj).1 (And.intro (box j hj).2.1 (box j hj).2.2.1)
  have amp (j : ℕ) (hj : j≤k+2) : 1/A≤|phaseAmplitude D.flat δ (z j)| := by
    rw [physical_amplitude D.flat dp]; exact (box j hj).2.2.2
  obtain ⟨nz,_,loglaw⟩ := law δ p k dp dμ entry path (amp k (by omega)) (amp (k+1) (by omega))
  obtain ⟨_,momlaw⟩ := mom δ p k dp dc entry (fun j hj => path j (by omega))
  let y := (z k).1
  let X := phaseValue D.flat δ (z k)
  let l := Real.log X
  let u := phaseSharp D.flat δ y
  let Q := Real.exp (2*l)
  have qi : Q=X^2 := R4.Action.exp_log_sq nz
  have reg := sub (box k (by omega)).1
  have slope : a D y ≠ 0 := reg.2.2.ne'
  have ff : (a D y)^2*drive (b D y) l = Robust.b (reference D) y-(a D y)^2*Q/2 := by
    change (a D y)^2*((2*Robust.b (reference D) y/(a D y)^2)/2-Q/2)=_
    field_simp [slope]
  have d0 : 0≤δ^3+δ^2*(1-D.flat.gap)^k := add_nonneg (pow_nonneg dp.le _) (mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr D.flat.gap_le_one) _))
  refine ⟨nz,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left L J) d0)
    convert loglaw using 2
    change Real.log (phaseValue D.flat δ (z (k+2)))-(l+δ*(2*u)+δ^2*((a D y)^2*drive (b D y) l-u^2+2*logCubic D.flat y*Q+2*logConstant D.flat y))=_
    rw [ff]; ring
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right L J) d0)
    convert momlaw using 2
    change phaseSharp D.flat δ (z (k+2)).1-(u+δ*(2*(a D y)^2*drive (b D y) l)+δ^2*(-(a D y)^2*Q*u))=_
    rw [show 2*(a D y)^2*drive (b D y) l=2*((a D y)^2*drive (b D y) l) by ring,ff,qi]; ring

#print axioms fast_pair_prefix
end EoS.R5.ConeMetric.Fields

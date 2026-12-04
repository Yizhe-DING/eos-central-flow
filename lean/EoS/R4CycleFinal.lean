module

public import EoS.R4CycleCapture
public import EoS.R4CycleGlobal

@[expose] public section
noncomputable section
namespace EoS.R4.Branch
open Filter Topology

/-- True cycles with both the spectral sign and bounded-seed attraction. -/
theorem cycles : CycleStatement := cycles_of_capture capture

example : type_of% capture = CaptureStatement := rfl
example : type_of% cycles = CycleStatement := rfl

/-- A nonzero cubic with negative drift and positive normalized seed excess.
The threshold works simultaneously for the two initial signs. -/
theorem cubic_capture_witness :
    ∃ D : Data, D.φ (0,0)≠0 ∧ kappa D 0= -2 ∧
    ∃ μ : ℝ, 0<μ ∧ ∀ ε : ℝ, 0<ε → ε≤μ →
      ∃ p q : Plane, p≠q ∧ planar D ε p=q ∧ planar D ε q=p ∧
      ∀ x : ℝ, |x|=Real.sqrt ε*Real.exp (-1) →
        Tendsto (fun n : ℕ => min (dist ((planar D ε)^[n] (x,0)) p)
          (dist ((planar D ε)^[n] (x,0)) q)) atTop (𝓝 0) := by
  obtain ⟨_,_,D,_,_,hd,hh,hk,nonzero⟩ := witnesses
  obtain ⟨μ,hμ,h⟩ := cycles D hd hh 1 zero_le_one
  refine ⟨D,nonzero,hk,μ,hμ,?_⟩
  intro ε he hem
  obtain ⟨p,q,d,pq,qp,_,conv⟩ := h ε he hem
  exact ⟨p,q,d,pq,qp,fun x hx => conv (by rw [hk]; norm_num) 1 x zero_le_one le_rfl hx⟩

#print axioms capture
#print axioms cycles
#print axioms cubic_capture_witness
end EoS.R4.Branch

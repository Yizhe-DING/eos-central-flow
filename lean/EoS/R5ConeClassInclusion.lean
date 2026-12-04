module
public import EoS.R5ConeStatement

/-! Inclusion between the two frozen R5-04 cone classes after restriction
to the same small tube. The class inclusion also transfers all three laws. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone
open Flat (Vec Pt)
variable {m q : ℕ}

theorem split_of_isotropic {D : Flat.Data m q} {ρ : ℝ → Pt m q → Pt m q}
    (adm : ConeAdmissible D ρ) : SplitAdmissible D ρ := by
  intro K hK y₀ hy₀
  obtain ⟨V,op,mem,sub,r,C,hr,hC,law⟩ := adm K hK y₀ hy₀
  let r' := min r (1/2)
  have enlarge {ε z ξ} (a : InCone D K r' ε z ξ) : InCone D K r ε z ξ :=
    ⟨a.1.trans (min_le_left ..),a.2.1,a.2.2.1.trans (min_le_left ..),a.2.2.2⟩
  refine ⟨V,op,mem,sub,r',C,lt_min hr (by norm_num),hC,?_⟩
  intro y hy ξ ε cone
  have p := law y hy ξ ε (enlarge cone)
  obtain ⟨L,df,iso⟩ := p.fiber
  obtain ⟨A,da,bnd⟩ := p.base
  let w := scale D ε y ξ
  have unit := D.unit y (sub hy)
  have x : |inner ℝ (D.v y) ξ| ≤ 1/2 := (abs_real_inner_le_norm ..).trans
    (by rw [unit,one_mul]; exact cone.1.trans (min_le_right ..))
  have wn : 0 ≤ w := add_nonneg cone.2.1 (sq_nonneg _)
  have w1 : w ≤ 1 := by
    have e : ε≤1/2 := cone.2.2.1.trans (min_le_right ..)
    have xx := pow_le_pow_left₀ (abs_nonneg _) x 2
    rw [sq_abs] at xx; dsimp [w,scale]; linarith
  have sw : w ≤ Real.sqrt w := by
    have s1 : Real.sqrt w ≤ 1 := by simpa using Real.sqrt_le_sqrt w1
    have eq := Real.sq_sqrt wn
    nlinarith only [eq,mul_le_mul_of_nonneg_left s1 (Real.sqrt_nonneg w)]
  change ‖L‖ ≤ C*w at iso
  refine ⟨p.size,p.parity,⟨L,df.mono (fun _ hx => enlarge hx),?_,?_⟩,
    ⟨A,da.mono (fun _ hx => ⟨hx.1,enlarge hx.2⟩),bnd⟩,p.critical,p.stable⟩
  · exact (L.le_opNorm _).trans (by rw [unit,mul_one]; exact iso)
  · intro u _
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (iso.trans (mul_le_mul_of_nonneg_left sw hC.le)) (norm_nonneg u))

/-- The frozen P-core in the initially proposed isotropic class follows
from the result for the class with the directional derivative bounds. -/
theorem isotropic_core_of_split (h : SplitCoreStatement) : CoreStatement :=
  ⟨fun m q hm D adm => h.1 m q hm D (split_of_isotropic adm),
    fun m q hm D adm => h.2.1 m q hm D (split_of_isotropic adm),
    fun m q hm D adm => h.2.2 m q hm D (split_of_isotropic adm)⟩

#print axioms split_of_isotropic
#print axioms isotropic_core_of_split
end EoS.R5.Cone

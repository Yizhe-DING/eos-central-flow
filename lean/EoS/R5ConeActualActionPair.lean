module
public import EoS.R5ConeFastReadout
public import EoS.R5ConeMeasuredPair
public import EoS.R5ConeSlowPair
public import EoS.R5ConePrefixDrift

/- Goal: instantiate the corrected action law for all actual split-cone
prefixes on a regular compact tube. Progress: combine all four measurements
and compare with physical action. Next: remove the box by continuation. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric.Fields
open Cone Cone.Critical Confinement R3.Action R4.Action ConeAction.Pair Coordinates
open Flat (Vec Pt)
open Set
variable {m q : ℕ}

/-- The box only bounds the actual finite prefix. The sole entrance
hypothesis is the original quadratic stable bound at time zero. -/
theorem actual_action_pair (D : Cone.Data m q) (adm : SplitAdmissible D.flat D.remainder)
    {S : Set (Vec m)} (hs : IsCompact S) (sub : S ⊆ regular D) {A B : ℝ} (hA : 1≤A) :
    LocalActionPair D S A B := by
  obtain ⟨G,sG,model⟩ := measured_pair_law
  obtain ⟨H,α,hH,hα,readout⟩ := box_readout D sG hs sub hA
  obtain ⟨K,hK,valid,pack⟩ := packed_box D hs sub (A:=A) (C:=H)
  obtain ⟨L,μ₁,hL,hμ₁,fast⟩ := fast_pair_prefix D adm hs sub (B:=B) hA
  obtain ⟨J,μ₂,hJ,hj,slow⟩ := slow_pair_prefix D adm hs sub (B:=B) hA
  let M := max L J
  have jM : J≤M := le_max_right ..
  have lM : L≤M := le_max_left ..
  obtain ⟨C,μ,hC,hμ,law⟩ := model hK (fun x hx => ⟨(valid x hx).1,(valid x hx).2.1⟩)
    (fun x hx => (valid x hx).2.2) M (hJ.le.trans jM)
  refine ⟨physicalCorrected D G,max H C,min α (min μ₁ (min μ₂ μ)),hC.trans_le (le_max_right ..),by positivity,?_,?_⟩
  · intro δ z dp dt box
    exact (readout δ z dp (dt.trans (min_le_left ..)) box).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) dp.le)
  intro δ p k dp dt entry z box
  obtain ⟨dα,dt⟩ := le_min_iff.mp dt
  obtain ⟨dμ₁,dt⟩ := le_min_iff.mp dt
  obtain ⟨dj,dμ⟩ := le_min_iff.mp dt
  let v (i : ℕ) := physicalRaw D δ (z i)
  let b₁ (i : ℕ) := beta D (z i).1
  let θ := (1-D.flat.gap)^k
  let h := δ^3+δ^2*θ
  have th0 : 0≤θ := pow_nonneg (sub_nonneg.mpr D.flat.gap_le_one) _
  have th1 : θ≤1 := pow_le_one₀ (sub_nonneg.mpr D.flat.gap_le_one) (by linarith [D.flat.gap_pos])
  have d2 : 0≤δ^2 := sq_nonneg δ
  have d3 : 0≤δ^3 := pow_nonneg dp.le _
  have dh : δ^3≤h := le_add_of_nonneg_right (mul_nonneg d2 th0)
  have hh : 0≤h := d3.trans dh
  have ⟨nz,lg,mo⟩ := fast δ p k dp dμ₁ entry box
  have ⟨sa,sb,other,der⟩ := slow δ p k dp dj entry box nz
  have yb := box k (by omega)
  have ⟨_,lb,ub⟩ := readout δ (z k) dp dα yb
  have mem := pack δ (z k) yb.1 lb ub
  have err := law δ θ (v k) (b₁ k) (v (k+2)) (b₁ (k+2)) dp dμ th0 th1 mem
    (der.trans (mul_le_mul_of_nonneg_right jM d2))
    (fun i a b c d => (other i a b c d).trans (mul_le_mul_of_nonneg_right jM d2)) (by
      intro i
      fin_cases i
      · exact sa.trans (mul_le_mul jM dh d3 (hJ.le.trans jM))
      · exact sb.trans (mul_le_mul jM dh d3 (hJ.le.trans jM))
      · exact lg.trans (mul_le_mul_of_nonneg_right lM hh)
      · exact mo.trans (mul_le_mul_of_nonneg_right lM hh))
  have κ : drift (v k)=Cone.kappa D (z k).1 := drift_eq D (sub yb.1) _ _
  rw [κ,show 2*Cone.kappa D (z k).1*δ^2=2*δ^2*Cone.kappa D (z k).1 by ring] at err
  exact err.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hh)

#print axioms actual_action_pair
end EoS.R5.ConeMetric.Fields

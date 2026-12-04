module
public import EoS.R5FermiAdaptedAdmissible
public import EoS.R5ConeActionEntry

/-! R5-04. Target: propagate the restart data on an adapted physical chart.
Progress: keep the actual chart preimage, position, stable norm and both
sides of the amplitude annulus. Next: apply the exact clock rescaling to
the entrance on a later patch. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Filter Set
open scoped ContDiff Topology InnerProductSpace
variable {m q d : ℕ}

theorem adapted_prefix (hm : 1≤m) (D : Data m q d) (ad : Adapted D)
    (core : Cone.CoreFor (fun D => Cone.SplitAdmissible D.flat D.remainder))
    {T : ℝ} {Y : ℝ → Vec m} (hT : 0≤T) (flow : Cone.Flow (asCone D) T Y)
    {G B M : ℝ} (gain : ∀ t∈Icc 0 T, Real.exp (∫ x in (0:ℝ)..t, Cone.kappa (asCone D) (Y x)) ≤ G)
    (hB : 0≤B) (hM : 0≤M) :
    ∃ C μ : ℝ, 1≤C ∧ 0<μ ∧ ∀ ε E p, 0<ε → ε≤μ → 0≤E → E≤M →
      Flat.Entry D.flat B ε E (Y 0) p → ∀ k : ℕ, k*ε≤T →
      let z := orbit D ε p k
      let q := D.chart.symm z
      z∈D.chart.target ∧ q.1∈Cone.Confinement.regular (asCone D) ∧
      ‖q.1-Y (k*ε)‖≤C*Real.sqrt ε ∧ ‖q.2‖≤C*Real.sqrt ε ∧
      ‖Flat.perp D.flat q.1 q.2‖≤C*ε ∧
      1/C≤Cone.Confinement.ampPhase (asCone D) ε q ∧ Cone.Confinement.ampPhase (asCone D) ε q≤C ∧
      |Cone.action (asCone D) ε q-Cone.action (asCone D) ε p *
        Real.exp (∫ t in (0:ℝ)..(k*ε), Cone.kappa (asCone D) (Y t))|≤C*Real.sqrt ε := by
  let Q := asCone D
  have adm := adapted_admissible D ad
  obtain ⟨K,A,μ₀,hK,sub,_,hA,hμ₀,mone,pre⟩ :=
    Cone.Covariance.controlled_prefix_bounded core.1 hm Q adm hT flow hB hM
  obtain ⟨J,μ₁,hJ,hμ₁,act⟩ := core.2.1 m q hm Q adm T Y hT flow B M hB hM
  obtain ⟨S,hS,regular,r,U,μ₂,hr,hU,hμ₂,tube,seed⟩ := Cone.Confinement.bounded_seed Q hT flow (M:=M) hB
  obtain ⟨s,hs,domain⟩ := compact_step_domain D hK sub
  obtain ⟨H,hH,box⟩ := Cone.Confinement.sublevel_box Q hS regular (U*G+J)
  let C := max H (max A J)
  have hc : H≤C := le_max_left ..
  have ac : A≤C := (le_max_left ..).trans (le_max_right ..)
  have jc : J≤C := (le_max_right ..).trans (le_max_right ..)
  let μ := min (min μ₀ (min μ₁ μ₂)) (min (s/2) ((min r (s/2)/A)^2))
  refine ⟨C,μ,hH.trans hc,by positivity,?_⟩
  intro ε E p he small hE hEM entry k hk
  obtain ⟨ss,rr⟩ := le_min_iff.mp small
  obtain ⟨s₀,ss'⟩ := le_min_iff.mp ss
  obtain ⟨s₁,s₂⟩ := le_min_iff.mp ss'
  have δp := Real.sqrt_pos.mpr he
  have δ₁ : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr (s₀.trans mone)
  have ds := (Real.sqrt_le_sqrt (le_min_iff.mp rr).2).trans_eq
    (Real.sqrt_sq (div_nonneg (le_min hr.le (by positivity)) hA.le))
  have smallA : A*Real.sqrt ε ≤ min r (s/2) := by
    simpa [mul_comm] using (le_div_iff₀ hA).mp ds
  have er : |ε|<s := by rw [abs_of_pos he]; linarith [(le_min_iff.mp rr).1]
  let q (j : ℕ) := (Cone.step Q ε)^[j] p
  have facts (j : ℕ) (hj : (j:ℝ)*ε≤T) := pre ε E p he s₀ hE hEM entry j hj
  have safe (j : ℕ) (hj : (j:ℝ)*ε≤T) :=
    domain (q j).1 (facts j hj).1 ε (q j).2 er ((facts j hj).2.2.1.trans_lt
      (lt_of_le_of_lt (smallA.trans (min_le_right ..)) (by linarith : s/2<s)))
  have phys : orbit D ε p k = D.chart (q k) := orbit_eq D ε p k (fun j hj => (safe j
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le : (j:ℝ)≤k) he.le).trans hk)).2)
  have inside := (safe k hk).1
  dsimp only
  rw [phys,D.chart.left_inv inside]
  have time : (k:ℝ)*ε ∈ Icc 0 T := ⟨by positivity,hk⟩
  have Hk := facts k hk
  have Sk := tube (k*ε) time (q k).1 (Hk.2.1.trans (smallA.trans (min_le_left ..)))
  have law := act ε E p he s₁ hE hEM entry k hk
  obtain ⟨_,_,cap₀⟩ := seed ε E p he s₂ hE hEM entry
  let g := Real.exp (∫ x in (0:ℝ)..(k*ε), Cone.kappa Q (Y x))
  have bd : Cone.action Q ε p * g ≤ U*G :=
    mul_le_mul ((le_abs_self _).trans cap₀) (gain _ time) (Real.exp_pos _).le (by linarith)
  have cap : Cone.action Q ε (q k) ≤ U*G+J := by
    have e := (abs_le.mp law.2).2
    change Cone.action Q ε (q k)-Cone.action Q ε p*g≤J*Real.sqrt ε at e
    linarith [mul_le_mul_of_nonneg_left δ₁ hJ.le]
  obtain ⟨low,high,_⟩ := box ε (q k) he Sk law.1 cap
  exact ⟨D.chart.map_source inside,regular Sk,Hk.2.1.trans (mul_le_mul_of_nonneg_right ac δp.le),
    Hk.2.2.1.trans (mul_le_mul_of_nonneg_right ac δp.le),
    Hk.2.2.2.1.trans (mul_le_mul_of_nonneg_right ac he.le),
    (one_div_le_one_div_of_le (by linarith : 0<H) hc).trans low,high.trans hc,
    law.2.trans (mul_le_mul_of_nonneg_right jc δp.le)⟩

#print axioms adapted_prefix
end EoS.R5.FermiCore

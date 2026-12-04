module
public import EoS.R5ConeStatement
public import EoS.R5FermiConeTangent

/-! Extract the stable derivative on an interior line segment from the exact
frozen R5-04 cone predicate. Both matching tests are genuine GD entrances. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiGauge.Model
open Flat (Vec Pt)
open Flat.Witness (vec2)
open Filter Topology

private abbrev unitStable : Vec 2 := EuclideanSpace.single 1 1

private theorem perp_seed (t w : ℝ) :
    Flat.perp data 0 (vec2 t w) = EuclideanSpace.single 1 w := by
  unfold Flat.perp
  change vec2 t w - inner ℝ axis (vec2 t w) • axis = _
  rw [show inner ℝ axis (vec2 t w) = t by simp [axis, EuclideanSpace.inner_single_left, vec2]]
  ext i
  fin_cases i <;> simp [vec2,axis,EuclideanSpace.single]

private theorem seed_scale (ε t w : ℝ) : Cone.scale data ε 0 (vec2 t w) = ε+t^2 := by
  simp [Cone.scale,data,axis,EuclideanSpace.inner_single_left,vec2]

private theorem entrance_neighborhood {t w r : ℝ} (ht : 0<t) (ht1 : t<1)
    (htr : t<r/2) (hw : |w|≤t^2) :
    {η | Cone.InCone data 1 r (t^2) 0 η} ∈ 𝓝 (vec2 t w) := by
  have ht2 : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1.le)]
  have wn : w^2 ≤ t^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg w) (hw.trans ht2) 2
  have hn : ‖vec2 t w‖ < r := by
    have := (show ‖vec2 t w‖ ^2 = t^2+w^2 by
      simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,vec2])
    nlinarith [sq_nonneg t, norm_nonneg (vec2 t w),sq_pos_of_pos (show 0<r-2*t by linarith)]
  have stable : ‖Flat.perp data 0 (vec2 t w)‖ < Cone.scale data (t^2) 0 (vec2 t w) := by
    rw [perp_seed,seed_scale]
    simp only [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs]
    linarith [sq_pos_of_pos ht]
  have hs : Continuous (fun η => ‖Flat.perp data 0 η‖) := by unfold Flat.perp; fun_prop
  have hc : Continuous (fun η => Cone.scale data (t^2) 0 η) := by unfold Cone.scale; fun_prop
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hn,
    (isOpen_lt hs hc).mem_nhds stable] with z hzr hzk
  exact ⟨hzr.le,sq_nonneg t,ht2.trans (by linarith),by simpa using hzk.le⟩

private theorem line_deriv (t w : ℝ) : HasDerivAt (fun v => vec2 t v) unitStable w := by
  have eq : (fun v => vec2 t v) = fun v => vec2 t 0 + v • unitStable := by
    funext v
    ext i
    fin_cases i <;> simp [vec2,unitStable,EuclideanSpace.single]
  rw [eq]
  convert (hasDerivAt_const w (vec2 t 0)).add ((hasDerivAt_id w).smul_const unitStable) using 1 <;> first | rfl | simp

/-- R5-04 §3 fails for every extension agreeing just at the two reachable
endpoints, irrespective of how it is defined elsewhere in the cone. -/
theorem no_cone_entrance_fit (r₀ : ℝ) (hr₀ : 0<r₀) :
    ¬ ∃ ρ : ℝ → Pt 2 1 → Pt 2 1, Cone.ConeAdmissible data ρ ∧
      ∀ t : ℝ, 0<t → t<r₀ → ∀ w : ℝ, w=t^2 ∨ w= -(t^2) →
        (ρ (t^2) (seed t w)).1 1 = (remainder (t^2) (seed t w)).1 1 := by
  rintro ⟨ρ,admissible,matchY⟩
  obtain ⟨V,_,hV,_,r,C,hr,hC,est⟩ := admissible 1 zero_le_one 0 (Set.mem_univ _)
  let s := min r₀ (min 1 (r/2))
  have hs : 0<s := lt_min hr₀ (lt_min zero_lt_one (by linarith))
  apply no_isotropic_entrance_fit s C hs hC
  refine ⟨fun t w => (ρ (t^2) (seed t w)).1 1,?_⟩
  intro t ht hts
  obtain ⟨ht₀,hts'⟩ := lt_min_iff.mp hts
  obtain ⟨ht1,htr⟩ := lt_min_iff.mp hts'
  refine ⟨?_,matchY t ht ht₀⟩
  intro w hw
  have inside := entrance_neighborhood ht ht1 htr (abs_le.mpr hw)
  obtain ⟨L,hL,hC'⟩ := (est 0 hV (vec2 t w) (t^2) (mem_of_mem_nhds inside)).fiber
  have along := (hL.hasFDerivAt inside).comp_hasDerivAt w (line_deriv t w)
  let π : Vec 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  have result := π.hasFDerivAt.comp_hasDerivAt w along
  change HasDerivAt (fun v => (ρ (t^2) (seed t v)).1 1) ((L unitStable) 1) w at result
  refine ⟨result.differentiableAt,?_⟩
  rw [result.deriv]
  change ‖L‖ ≤ C * Cone.scale data (t^2) 0 (vec2 t w) at hC'
  rw [seed_scale] at hC'
  calc |(L unitStable) 1| ≤ ‖L unitStable‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (L unitStable) 1
       _ ≤ ‖L‖ * ‖unitStable‖ := L.le_opNorm _
       _ ≤ _ := by simpa [unitStable,EuclideanSpace.single,PiLp.norm_single] using hC'

theorem actual_not_cone_admissible : ¬ Cone.ConeAdmissible data remainder := by
  intro h
  exact no_cone_entrance_fit 1 zero_lt_one ⟨_,h,fun _ _ _ _ _ => rfl⟩

#print axioms no_cone_entrance_fit
#print axioms actual_not_cone_admissible
end EoS.R5.FermiGauge.Model

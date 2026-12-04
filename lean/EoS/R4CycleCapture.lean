module

public import EoS.R4CycleAttraction
public import EoS.R4CycleBranchMatch
public import EoS.R4CycleCaptureStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Branch
open Set Filter Topology
open Capture

/-- Uniform two-sided attraction in the scaled coordinates of the actual recurrence. -/
theorem capture : CaptureStatement := by
  intro D hd hh hk
  obtain ⟨C,cs,co,fix⟩ := field_branch D hh
  obtain ⟨r,hr,basin⟩ := positive_basin D hd hh hk C cs co fix
  have spectrum := matching_spectrum D hd hh C cs co fix
  let neg : Plane := (-root D,0)
  have sw : one D (0,neg)=centre D := by rw [one_zero]; simp [neg,centre]
  have cont := (one_smooth D).continuous.continuousAt (x:=(0,neg))
  obtain ⟨d,hdpos,switch⟩ := Metric.continuousAt_iff.mp cont r hr
  have ev := spectrum.and (basin.filter_mono nhdsWithin_le_nhds)
  obtain ⟨s,hs,small⟩ := Metric.mem_nhdsWithin_iff.mp ev
  let z := min d s
  have hz : 0<z := lt_min hdpos hs
  let ρ := min r (d/2)
  have hρ : 0<ρ := lt_min hr (by positivity)
  refine ⟨ρ,z^2/4,hρ,by positivity,?_⟩
  intro ε he he'
  let t := Real.sqrt ε
  have ht : 0<t := Real.sqrt_pos.mpr he
  have sq : t^2=ε := Real.sq_sqrt he.le
  have nt : dist t 0<z := by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; nlinarith only [sq,he',hz,sq_pos_of_pos hz,ht]
  have ts : dist t 0<s := nt.trans_le (min_le_right ..)
  obtain ⟨⟨distinct,fixp,sign⟩,attract⟩ := small (show t∈Metric.ball 0 s ∩ ({(0:ℝ)}ᶜ : Set ℝ) from ⟨ts,ht.ne'⟩)
  let T := planar D (t^2)
  let p := scale t (C t)
  use p
  rw [←sq] at *
  refine ⟨distinct,fixp,⟨sign.1,sign.2.1 hk⟩,?_⟩
  intro x v init
  let b : Plane := (x/t,v/t)
  have b_phys : scale t b=(x,v) := Prod.ext (by change t*(x/t)=x; field_simp) (by change t*(v/t)=v; field_simp)
  have a : |(|x|/t)-root D|+|v/t|≤ρ := by simpa only [←sq,Real.sqrt_sq ht.le] using init
  have bound : max |(|x|/t)-root D| |v/t| ≤ ρ := max_le (by linarith only [a,abs_nonneg (v/t)]) (by linarith only [a,abs_nonneg (|x|/t-root D)])
  change Tendsto (fun n : ℕ => min (dist (T^[n] (x,v)) p) (dist (T^[n] (x,v)) (T p))) atTop (𝓝 0)
  rw [←b_phys]
  by_cases hx : 0≤x
  · have near : dist b (centre D)≤r := by
      rw [abs_of_nonneg hx] at bound
      simpa only [Prod.dist_eq,Real.dist_eq,sub_zero,b,centre] using bound.trans (min_le_left r (d/2))
    exact pair_converges hd (attract ht.ne' b near)
  · have near : dist b neg≤ρ := by
      have eq : x/t-(-root D) = - (|x|/t-root D) := by rw [abs_of_neg (lt_of_not_ge hx)]; ring
      simpa only [Prod.dist_eq,Real.dist_eq,sub_zero,b,neg,eq,abs_neg] using bound
    have nd : dist (t,b) (0,neg)<d := by
      rw [Prod.dist_eq,max_lt_iff]
      exact ⟨nt.trans_le (min_le_left ..),near.trans_lt ((min_le_right r (d/2)).trans_lt (by linarith))⟩
    have h := switch nd
    rw [sw] at h
    have pos := pair_converges hd (attract ht.ne' (one D (t,b)) h.le)
    apply (tendsto_add_atTop_iff_nat 1).1
    simpa only [Function.iterate_succ_apply,one_gd,T,p] using pos
end EoS.R4.Branch

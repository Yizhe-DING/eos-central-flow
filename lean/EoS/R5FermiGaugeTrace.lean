module

public import EoS.R5RobustStatement
public import EoS.R5FermiGaugeStatement
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/- Target: extract the scalar entrance factor from the full frozen admissibility
   predicate by restricting the operator coefficient to a fixed pair of axes. -/
@[expose] public section
noncomputable section
namespace EoS.R5.GaugeTest
open Flat (Vec Pt)
open Flat.Witness (vec2)
open scoped ContDiff

private abbrev Inputs := ℝ × ℝ × ℝ
private abbrev e (i : Fin 2) : Vec 2 := EuclideanSpace.single i 1

private theorem vec2_norm_sq (x w : ℝ) : ‖vec2 x w‖^2 = x^2+w^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, vec2]

private theorem smooth_input :
    ContDiff ℝ ∞ (fun p : Inputs => (((0 : Vec 2),vec2 p.2.1 p.2.2),p.1)) := by
  have axes (x w : ℝ) : vec2 x w = x • e 0 + w • e 1 := by
    ext i
    fin_cases i <;> simp [vec2,e,EuclideanSpace.single]
  simp_rw [axes]
  fun_prop

private theorem coord_bound (v : Vec 2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

/-- On the stable axis only ε=x=0 is used. On actual entrances the comparison
   with d is needed only for x=t, ε=t² and the two stable choices w=±t². -/
theorem entranceFactor_of_admissible (D : Flat.Data 2 1) (ρ : ℝ → Pt 2 1 → Pt 2 1)
    (d : ℝ → ℝ → ℝ) (base : 0 ∈ D.openSet) (axis : D.v 0 = EuclideanSpace.single 0 1)
    (admissible : Robust.Admissible D ρ)
    (fit : ∀ t : ℝ, 0 < t → ∀ w : ℝ, w=t^2 ∨ w= -t^2 →
      (ρ (t^2) (0,vec2 t w)).1 1 = d t w) : EntranceFactor d := by
  obtain ⟨V,hV,mem,_,r,C,hr,hC,A,smooth,bounds⟩ := admissible 0 base
  let R (p : Inputs) : ℝ := (A ((0,vec2 p.2.1 p.2.2),p.1) (e 0)) 1
  let radius := min 1 (r/2)
  have rad : 0 < radius := lt_min zero_lt_one (by linarith)
  have unit : ‖e 0‖ = 1 := by simp [e,EuclideanSpace.single,PiLp.norm_single]
  have smA : ContDiffAt ℝ ∞ A ((0,0),0) := by
    apply smooth.contDiffAt
    apply ((hV.prod Metric.isOpen_ball).prod isOpen_Ioo).mem_nhds
    exact ⟨⟨mem,Metric.mem_ball_self hr⟩,by simpa using And.intro (neg_lt_zero.mpr hr) hr⟩
  have smR : ContDiffAt ℝ 1 R 0 := by
    let slice (p : Inputs) := (((0 : Vec 2),vec2 p.2.1 p.2.2),p.1)
    have at0 : slice 0 = ((0,0),0) := by
      dsimp [slice]
      congr 2
      ext i
      fin_cases i <;> simp [vec2]
    have ha := (at0 ▸ smA : ContDiffAt ℝ ∞ A (slice 0)).comp (f := slice) 0 smooth_input.contDiffAt
    have applied := ha.clm_apply (contDiffAt_const (c:=e 0))
    exact ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).contDiff.contDiffAt.comp 0 applied).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  refine ⟨R,C,radius,hC,rad,smR,?_,?_⟩
  · intro w hw
    have hscale : ‖vec2 0 w‖^2 = w^2 := by simp [vec2_norm_sq]
    have hn : ‖vec2 0 w‖ = |w| :=
      (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rwa [sq_abs])
    have hw' : ‖vec2 0 w‖ ≤ r := by
      rw [hn]
      exact hw.le.trans ((min_le_right 1 (r/2)).trans (by linarith))
    have size := (bounds 0 mem (vec2 0 w) hw' 0 le_rfl hr.le).1
    calc
      |R (0,0,w)| ≤ ‖A ((0,vec2 0 w),0) (e 0)‖ := coord_bound _ _
      _ ≤ ‖A ((0,vec2 0 w),0)‖ * ‖e 0‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C*w^2 := by simpa [unit,hscale] using size
  · intro t ht htR w hw
    have ht1 := htR.trans_le (min_le_left 1 (r/2))
    have htr := htR.trans_le (min_le_right 1 (r/2))
    have ht2 : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1.le)]
    have he : t^2 ≤ r := by linarith
    have w2 : w^2 = (t^2)^2 := by rcases hw with rfl | rfl <;> ring
    have wn : w^2 ≤ t^2 := by rw [w2]; exact pow_le_pow_left₀ (sq_nonneg t) ht2 2
    have hn : ‖vec2 t w‖ ≤ r := by
      have h := vec2_norm_sq t w
      have h2 : (2*t)^2 ≤ r^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith [norm_nonneg (vec2 t w),sq_nonneg t]
    have eq : inner ℝ (D.v 0) (vec2 t w) = t := by
      simp [axis,EuclideanSpace.inner_single_left,vec2]
    have err := (bounds 0 mem (vec2 t w) hn (t^2) (sq_nonneg t) he).2.1
    rw [eq,axis] at err
    let v := (ρ (t^2) (0,vec2 t w)).1 - A ((0,vec2 t w),t^2) (t • e 0)
    calc
      |d t w - t*R (t^2,t,w)| = |v 1| := by
        simp [v,← fit t ht w hw,R]
      _ ≤ ‖v‖ := coord_bound _ _
      _ ≤ C*(t^2+t^2+w^2)^2 := by
        simpa [v,vec2_norm_sq,add_assoc] using err

#print axioms entranceFactor_of_admissible
end EoS.R5.GaugeTest

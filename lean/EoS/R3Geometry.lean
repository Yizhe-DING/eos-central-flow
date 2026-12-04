module

public import EoS.R3Data

@[expose] public section
noncomputable section
namespace EoS.R3
open EoS.Sliding (Point)

theorem gd_eq_next {A : ℝ → ℝ} (hA : Good A) (ε : ℝ) (p : Point) :
    gd A ε p = next A ε p := by
  obtain ⟨x,r,z⟩ := p
  have da := (hA.1.differentiable (by simp) z).hasDerivAt
  have dx := ((((hasDerivAt_id x).pow 2).const_mul (sharp A r z)).div_const 2).add_const (ε*tilt A r z)
  have f := (hasDerivAt_id r).const_mul (A z)
  have dr := ((((f.const_add 2).add (f.pow 2)).mul_const (x^2)).div_const 2).add
    ((((hasDerivAt_id r).const_mul (A z*(1+z))).const_sub (-z)).const_mul ε)
  have v := da.mul_const r
  have dz := ((((v.const_add 2).add (v.pow 2)).mul_const (x^2)).div_const 2).add
    (((hasDerivAt_id z).neg.sub ((da.mul ((hasDerivAt_id z).const_add 1)).mul_const r)).const_mul ε)
  unfold gd next
  dsimp only
  change HasDerivAt (fun v => loss A ε v r z) _ x at dx
  change HasDerivAt (fun v => loss A ε x v z) _ r at dr
  change HasDerivAt (fun v => loss A ε x r v) _ z at dz
  rw [dx.deriv,dr.deriv,dz.deriv]
  unfold sharp
  congr 1 <;> dsimp <;> ring

theorem good_one : Good (fun _ => 1) := by
  refine ⟨contDiff_const, ?_⟩
  intro z
  simp
  norm_num

theorem sliding_loss (ε x r z : ℝ) : loss (fun _ => 1) ε x r z = Sliding.loss ε x r z := by
  simp [loss,sharp,tilt,Sliding.loss,Sliding.s]

theorem sliding_orbit (ε x : ℝ) (k : ℕ) :
    orbit (fun _ => 1) ε x k = Sliding.orbit ε x k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [orbit, Sliding.orbit, ih, gd, Sliding.step, sliding_loss]

theorem variable_slope : Good (fun z : ℝ => 1 + Real.sin z / 4) := by
  refine ⟨by fun_prop, fun z => ?_⟩
  have hd := ((Real.hasDerivAt_sin z).div_const 4).const_add 1
  rw [hd.deriv]
  have h := abs_le.mp (Real.abs_cos_le_one z)
  have hs := abs_le.mp (Real.abs_sin_le_one z)
  constructor
  · linarith
  constructor
  · linarith
  · apply abs_le.mpr
    constructor <;> linarith

theorem central_coefficients {A : ℝ → ℝ} (_hA : Good A) (t : ℝ) (ht : 0 ≤ t) :
    let sr := deriv (fun r => sharp A r t) 0
    let sz := deriv (sharp A 0) t
    let hr := deriv (fun r => tilt A r t) 0
    let hz := deriv (tilt A 0) t
    sr*hr+sz*hz = -(A t)^2*(1+t) ∧ sr^2+sz^2 = (A t)^2 ∧
    0 < 2*(1+t) ∧ hr+sr*(2*(1+t))/2 = 0 ∧ -(hz+sz*(2*(1+t))/2) = 1 := by
  dsimp only
  have f := (hasDerivAt_id (0:ℝ)).const_mul (A t)
  have a : deriv (fun r => sharp A r t) 0 = A t := by
    have H := ((f.const_add 2).add (f.pow 2)).deriv
    change deriv (fun r => sharp A r t) 0 = _ at H
    simpa using H
  have b : deriv (fun r => tilt A r t) 0 = -(A t*(1+t)) := by
    simp [tilt]
  have c : sharp A 0 = fun _ => 2 := by funext z; simp [sharp]
  have d : tilt A 0 = fun z => -z := by funext z; simp [tilt]
  rw [a,b,c,d]
  simp
  exact ⟨by ring, by linarith, by ring⟩

end EoS.R3

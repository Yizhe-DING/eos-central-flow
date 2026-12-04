module

public import EoS.Statements

@[expose] public section
noncomputable section
namespace EoS.Sliding

def tilt (r z : ℝ) : ℝ := -z-(1+z)*r

private theorem s_deriv (r : ℝ) : HasDerivAt s (1+2*r) r := by
  convert (((hasDerivAt_id r).const_add 2).add ((hasDerivAt_id r).pow 2)) using 1
  · rfl
  · simp

private theorem tilt_r (r z : ℝ) : HasDerivAt (fun v => tilt v z) (-(1+z)) r := by
  convert (((hasDerivAt_id r).const_mul (1+z)).const_sub (-z)) using 1
  · rfl
  · simp

private theorem tilt_z (r z : ℝ) : HasDerivAt (tilt r) (-1-r) z := by
  convert (hasDerivAt_id z).neg.sub (((hasDerivAt_id z).const_add 1).mul_const r) using 1
  · rfl
  · simp

theorem step_eq (ε : ℝ) (p : Point) :
    step ε p = ⟨-(1+p.r+p.r^2)*p.x,
      p.r+ε*(1+p.z)-(1+2*p.r)*p.x^2/2, p.z+ε*(1+p.r)⟩ := by
  obtain ⟨x,r,z⟩ := p
  have dx := ((((hasDerivAt_id x).pow 2).const_mul (s r)).div_const 2).add_const (ε*tilt r z)
  have dr := (((s_deriv r).mul_const (x^2)).div_const 2).add ((tilt_r r z).const_mul ε)
  have dz := ((tilt_z r z).const_mul ε).const_add (s r*x^2/2)
  change HasDerivAt (fun v => loss ε v r z) _ x at dx
  change HasDerivAt (fun v => loss ε x v z) _ r at dr
  change HasDerivAt (fun v => loss ε x r v) _ z at dz
  change Point.mk (x-_) (r-_) (z-_) = _
  rw [dx.deriv, dr.deriv, dz.deriv]
  dsimp [s]
  congr 1 <;> ring

theorem actual_recurrences {ε : ℝ} (he : 0 < ε) (x₀ : ℝ) (k : ℕ) :
    let p := orbit ε x₀ k
    let p' := orbit ε x₀ (k+1)
    q ε x₀ (k+1) = q ε x₀ k*(1+p.r+p.r^2)^2 ∧
      p'.r = p.r+ε*(1+p.z-q ε x₀ k/2-p.r*q ε x₀ k) ∧ p'.z=p.z+ε*(1+p.r) := by
  dsimp only
  change (step ε _).x^2/ε = _ ∧ (step ε _).r = _ ∧ (step ε _).z = _
  rw [step_eq]
  dsimp [q]
  refine ⟨by ring, ?_, rfl⟩
  field_simp
  ring

theorem geometry (r z : ℝ) :
    ContDiff ℝ ⊤ (fun p : (ℝ × ℝ) × ℝ => loss 0 p.1.1 p.1.2 p.2) ∧
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => tilt p.1 p.2) ∧
    loss 0 0 r z = 0 ∧ (∀ x, 0 ≤ loss 0 x r z) ∧
    7/4 ≤ s r ∧ deriv (fun u => deriv (fun v => loss 0 v r z) u) 0 = s r := by
  have hs : 7/4 ≤ s r := by unfold s; nlinarith [sq_nonneg (r+1/2)]
  have dx (u : ℝ) : deriv (fun v => loss 0 v r z) u = s r*u := by
    have d := congrArg Point.x (step_eq 0 ⟨u,r,z⟩)
    dsimp [step] at d
    unfold s
    linarith
  refine ⟨?_, ?_, by simp [loss], ?_, hs, ?_⟩
  · unfold loss s
    fun_prop
  · unfold tilt
    fun_prop
  · intro x
    simp only [loss, zero_mul, add_zero]
    have : 0 ≤ s r := by linarith
    positivity
  · simp_rw [dx]
    simp

/-- Along the proposed reference Y(t)=(0,t), verify the sharpness threshold,
    positive multiplier, complementarity, and both components of the ODE. -/
theorem central_data (t : ℝ) (ht : 0 ≤ t) :
    s 0 = 2 ∧ deriv s 0 = 1 ∧ 0 < 2*(1+t) ∧
    2*(1+t)*(2-s 0) = 0 ∧
    HasDerivAt (fun _ : ℝ => (0:ℝ))
      (-(deriv (fun v => tilt v t) 0 + deriv s 0*(2*(1+t))/2)) t ∧
    HasDerivAt (fun τ : ℝ => τ) (-deriv (tilt 0) t) t := by
  have ds := (s_deriv 0).deriv
  have dr := (tilt_r 0 t).deriv
  have dz := (tilt_z 0 t).deriv
  have hs : s 0 = 2 := by norm_num [s]
  rw [ds, dr, dz, hs]
  norm_num
  constructor
  · linarith
  · constructor
    · convert hasDerivAt_const t (0:ℝ) using 1
    · exact hasDerivAt_id t

#print axioms geometry
#print axioms central_data
#print axioms actual_recurrences
end EoS.Sliding

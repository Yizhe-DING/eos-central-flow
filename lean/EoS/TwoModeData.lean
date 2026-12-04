module

public import EoS.Prelude

@[expose] public section

/- Concrete loss data for a double critical eigenspace. Symmetric coordinates
   are ordered (11, 12, 22); the off-diagonal coordinate occurs twice in the
   Frobenius inner product. -/
noncomputable section
namespace EoS.TwoModeData

abbrev Normal := ℝ × ℝ
abbrev Valley := ℝ × ℝ × ℝ
abbrev Sym := ℝ × ℝ × ℝ

def psi (y : Valley) : Sym := (y.1 + y.2.1, y.2.2, y.1 - y.2.1)
def adj (m : Sym) : Valley := (m.1 + m.2.2, m.1 - m.2.2, 2 * m.2.1)
def innerY (y z : Valley) : ℝ := y.1*z.1 + y.2.1*z.2.1 + y.2.2*z.2.2
def frob (m n : Sym) : ℝ := m.1*n.1 + 2*m.2.1*n.2.1 + m.2.2*n.2.2
def scale (c : ℝ) (m : Sym) : Sym := (c*m.1, c*m.2.1, c*m.2.2)
def K (m : Sym) : Sym := psi (adj m)
def invK (m : Sym) : Sym := scale (1/2) m
def identity : Sym := (1, 0, 1)

theorem adjoint_identity (y : Valley) (m : Sym) :
    frob (psi y) m = innerY y (adj m) := by
  simp [psi, adj, frob, innerY]; ring

theorem psi_surjective : Function.Surjective psi := by
  rintro ⟨a,b,c⟩
  refine ⟨((a+c)/2, (a-c)/2, b), ?_⟩
  unfold psi; apply Prod.ext
  · dsimp; ring
  · apply Prod.ext <;> dsimp
    ring

theorem K_twice (m : Sym) : K m = scale 2 m := by
  unfold K psi adj scale; apply Prod.ext
  · dsimp; ring
  · apply Prod.ext <;> dsimp
    ring

theorem invK_two_sided (m : Sym) : K (invK m) = m ∧ invK (K m) = m := by
  rcases m with ⟨a,b,c⟩
  norm_num [K_twice, invK, scale]
  ring_nf
  simp

/-- The actual squared-norm polynomial, with the half included in the matrix
    I + psi(y)/2 multiplying the transverse variable. -/
def g (x : Normal) (y : Valley) : ℝ :=
  let p := psi y
  (x.1^2 + x.2^2 + ((1+p.1/2)*x.1 + p.2.1/2*x.2)^2 +
    (p.2.1/2*x.1 + (1+p.2.2/2)*x.2)^2)/2

def h (y : Valley) : ℝ := -2 * y.1

theorem smooth_data : ContDiff ℝ ⊤ (fun z : Normal × Valley => g z.1 z.2) ∧
    ContDiff ℝ ⊤ h := by
  constructor
  · unfold g psi; fun_prop
  · unfold h; fun_prop

theorem flat_valley (y : Valley) : g (0,0) y = 0 ∧ ∀ x, 0 ≤ g x y := by
  refine ⟨by simp [g], ?_⟩
  intro x; unfold g; positivity

/-- Coefficients of I + (I + psi(y)/2)^2. -/
def S (y : Valley) : Sym :=
  let p := psi y
  (2 + p.1 + (p.1^2+p.2.1^2)/4,
   p.2.1 + (p.1*p.2.1+p.2.1*p.2.2)/4,
   2 + p.2.2 + (p.2.1^2+p.2.2^2)/4)

theorem g_quadratic (x : Normal) (y : Valley) :
    g x y = ((S y).1*x.1^2 + 2*(S y).2.1*x.1*x.2 + (S y).2.2*x.2^2)/2 := by
  simp [g, S]; ring

private theorem deriv_quad (a b c t : ℝ) :
    deriv (fun v : ℝ => a*v^2+b*v+c) t = 2*a*t+b := by
  have d := ((((hasDerivAt_id t).pow 2).const_mul a).add ((hasDerivAt_id t).const_mul b)).add_const c
  convert d.deriv using 1 <;> simp
  ring

private theorem deriv_linear (a t : ℝ) : deriv (fun v : ℝ => a*v) t = a := by
  simp

theorem partial_one (a b : ℝ) (y : Valley) :
    deriv (fun v => g (v,b) y) a = (S y).1*a + (S y).2.1*b := by
  have slice : (fun v => g (v,b) y) = (fun v : ℝ =>
      (S y).1/2*v^2 + ((S y).2.1*b)*v + (S y).2.2*b^2/2) := by
    funext v; rw [g_quadratic]; dsimp; ring
  rw [slice, deriv_quad]; ring

theorem partial_two (a b : ℝ) (y : Valley) :
    deriv (fun v => g (a,v) y) b = (S y).2.1*a + (S y).2.2*b := by
  have slice : (fun v => g (a,v) y) = (fun v : ℝ =>
      (S y).2.2/2*v^2 + ((S y).2.1*a)*v + (S y).1*a^2/2) := by
    funext v; rw [g_quadratic]; dsimp; ring
  rw [slice, deriv_quad]; ring

def transverseHessian (y : Valley) : Sym :=
  (deriv (fun u : ℝ => deriv (fun v => g (v,0) y) u) 0,
   deriv (fun u : ℝ => deriv (fun v => g (v,u) y) 0) 0,
   deriv (fun u : ℝ => deriv (fun v => g (0,v) y) u) 0)

theorem hessian_eq (y : Valley) : transverseHessian y = S y := by
  simp only [transverseHessian, partial_one, partial_two, mul_zero, zero_add, add_zero, deriv_linear]

theorem other_mixed (y : Valley) :
    deriv (fun u : ℝ => deriv (fun v => g (u,v) y) 0) 0 = (S y).2.1 := by
  simp only [partial_two, mul_zero, add_zero, deriv_linear]

theorem hessian_zero : transverseHessian (0,0,0) = scale 2 identity := by
  rw [hessian_eq]; norm_num [S, psi, scale, identity]

def ray (t : ℝ) (y : Valley) : Valley := (t*y.1, t*y.2.1, t*y.2.2)

def directionalHessian (d : Valley) : Sym :=
  (deriv (fun t => (transverseHessian (ray t d)).1) 0,
   deriv (fun t => (transverseHessian (ray t d)).2.1) 0,
   deriv (fun t => (transverseHessian (ray t d)).2.2) 0)

theorem directional_hessian_eq (d : Valley) : directionalHessian d = psi d := by
  let p := psi d
  have aa : (fun t => (S (ray t d)).1) =
      (fun t : ℝ => (p.1^2+p.2.1^2)/4*t^2 + p.1*t + 2) := by
    funext t; simp [S, ray, p, psi]; ring
  have ab : (fun t => (S (ray t d)).2.1) =
      (fun t : ℝ => (p.1*p.2.1+p.2.1*p.2.2)/4*t^2 + p.2.1*t + 0) := by
    funext t; simp [S, ray, p, psi]; ring
  have bb : (fun t => (S (ray t d)).2.2) =
      (fun t : ℝ => (p.2.1^2+p.2.2^2)/4*t^2 + p.2.2*t + 2) := by
    funext t; simp [S, ray, p, psi]; ring
  simp only [directionalHessian, hessian_eq, aa, ab, bb, deriv_quad, mul_zero, zero_add]
  rfl

def gradH : Valley :=
  (deriv (fun t : ℝ => h (t,0,0)) 0, deriv (fun t : ℝ => h (0,t,0)) 0,
    deriv (fun t : ℝ => h (0,0,t)) 0)

theorem gradH_eq : gradH = (-2,0,0) := by
  simp [gradH, h, deriv_linear]

def pd (m : Sym) : Prop := ∀ x : Normal, x ≠ (0,0) →
  0 < m.1*x.1^2 + 2*m.2.1*x.1*x.2 + m.2.2*x.2^2

theorem identity_pd : pd identity := by
  rintro ⟨a,b⟩ hab
  simp only [identity, one_mul, mul_zero, zero_mul, add_zero]
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by intro hb; apply hab; simp [hb]
    simpa using sq_pos_of_ne_zero hb
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)

theorem target_data : scale (-1) (invK (psi gradH)) = identity ∧
    pd (scale (-1) (invK (psi gradH))) := by
  have e : scale (-1) (invK (psi gradH)) = identity := by
    rw [gradH_eq]; norm_num [psi, scale, invK, identity]
  exact ⟨e, e.symm ▸ identity_pd⟩

/-- The measured transverse Hessian is positive definite along the entire flat valley. -/
theorem transverse_pd (y : Valley) : pd (transverseHessian y) := by
  rw [hessian_eq]
  intro x hx
  have hn := identity_pd x hx
  simp [identity] at hn
  have hg : 0 < g x y := by unfold g; positivity
  linarith [g_quadratic x y]

def covariance (a : Normal) : Sym := (a.1^2, a.1*a.2, a.2^2)

/-- The three independent entries of the second equation of (6.1), at η=1. -/
theorem feedback_eq (a : Normal) :
    scale (-1) (psi gradH) - scale (1/2) (K (covariance a)) =
      (2-a.1^2, -(a.1*a.2), 2-a.2^2) := by
  rw [gradH_eq, K_twice]
  apply Prod.ext
  · change -1 * (-2 + 0) - 1/2*(2*a.1^2) = _
    ring
  · apply Prod.ext
    · change -1*0 - 1/2*(2*(a.1*a.2)) = _
      ring
    · change -1*(-2-0) - 1/2*(2*a.2^2) = _
      ring

#print axioms transverse_pd
#print axioms feedback_eq
#print axioms adjoint_identity
#print axioms psi_surjective
#print axioms K_twice
#print axioms invK_two_sided
#print axioms smooth_data
#print axioms flat_valley
#print axioms hessian_eq
#print axioms other_mixed
#print axioms hessian_zero
#print axioms directional_hessian_eq
#print axioms gradH_eq
#print axioms target_data
end EoS.TwoModeData

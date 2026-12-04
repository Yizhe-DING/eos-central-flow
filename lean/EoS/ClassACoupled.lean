module

public import EoS.ClassACoupledStatement
public import EoS.ClassAOrbit

@[expose] public section
noncomputable section
namespace EoS.Coupled
open EoS.ClassA (q budget)
open scoped ContDiff

/-- Freeze just the tangential coordinate for a single step. -/
def slice (D : Coeff) (z : ℝ) : ClassA.Coeff where
  a := D.a
  psi := fun x => D.psi x z
  smooth := D.smooth.comp (contDiff_id.prodMk contDiff_const)
  cubic := D.cubic
  remainder x := D.remainder x z

theorem step_eq (D : Coeff) (ε : ℝ) (p : Point) :
    let v := ClassA.step (slice D p.z) ε (p.x,p.y)
    step D ε p = ⟨v.1,v.2,p.z+ε-p.x^4*deriv (D.psi p.x) p.z⟩ := by
  obtain ⟨x,y,z⟩ := p
  have hx : (fun v => loss D ε v y z) =
      fun v => ClassA.loss (slice D z) ε v y - ε*z := by
    funext v
    dsimp [loss,ClassA.loss,slice]; ring
  have hy : (fun v => loss D ε x v z) =
      fun v => ClassA.loss (slice D z) ε x v - ε*z := by
    funext v
    dsimp [loss,ClassA.loss,slice]; ring
  have smooth : ContDiff ℝ ∞ (D.psi x) :=
    D.smooth.comp (contDiff_const.prodMk contDiff_id)
  have ps := (smooth.differentiable (by simp)).differentiableAt.hasDerivAt (x := z)
  have hz := ((ps.const_mul (x^4)).const_add ((2+y)*x^2/2+D.a*x^3/3)).sub
    (((hasDerivAt_id z).const_add y).const_mul ε)
  change HasDerivAt (loss D ε x y) _ z at hz
  simp only [step,ClassA.step,hx,hy,deriv_sub_const,hz.deriv]
  congr 1
  ring

theorem coupled_tracking : CoupledStatement := by
  intro D T M ε p ht hm he hx hi hs
  let path := orbit D ε p
  let v (k : ℕ) := ((path k).x, (path k).y)
  have next (k : ℕ) : v (k+1) =
      ClassA.step (slice D (path k).z) ε (v k) := by
    change ((step D ε (path k)).x,(step D ε (path k)).y) = _
    rw [step_eq]
  have normal (k : ℕ) : (v (k+1)).2 = (v k).2+ε*(1-q ε (v k).1/2) := by
    rw [next]
    exact ClassA.step_y _ he.ne' _ _
  have estimate := ClassA.envelope v ht hm he hx D.cubic hi hs rfl normal
    (fun _ _ hn hb => ClassA.coercive (D := slice D 0) he hn hb)
    (fun k hn hs hy => by rw [next]; exact ClassA.local_step (D := slice D (path k).z) he hn hs hy)
  have hb : 0 ≤ budget T M := by unfold budget; positivity
  have tang (k : ℕ) (hk : k*ε ≤ T) :
      |(path k).z-(p.z+k*ε)| ≤ k*(ε*budget T M)^2 := by
    induction k with
    | zero => simp [path,orbit]
    | succ k ih =>
      have hk0 : (k:ℝ)*ε ≤ T := by push_cast at hk; linarith
      have ih0 := ih hk0
      have hxb := (estimate k hk0).2.1
      change |(path k).x| ≤ Real.sqrt (ε*budget T M) at hxb
      have hx1 : |(path k).x| ≤ 1 := hxb.trans (by
        apply Real.sqrt_le_iff.mpr
        exact ⟨by norm_num,by linarith⟩)
      have x2 : (path k).x^2 ≤ ε*budget T M := by
        have hsq := mul_self_le_mul_self (abs_nonneg _) hxb
        nlinarith only [hsq,sq_abs (path k).x,Real.sq_sqrt (mul_nonneg he.le hb)]
      have x4 : (path k).x^4 ≤ (ε*budget T M)^2 := by
        rw [show (path k).x^4 = ((path k).x^2)^2 by ring]
        exact (sq_le_sq₀ (sq_nonneg _) (mul_nonneg he.le hb)).mpr x2
      have hd := D.tangential _ (path k).z hx1
      have hcorr : |(path k).x^4*deriv (D.psi (path k).x) (path k).z| ≤
          (ε*budget T M)^2 := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤(path k).x^4)]
        simpa using mul_le_mul x4 hd (abs_nonneg _) (sq_nonneg _)
      change |(step D ε (path k)).z - _| ≤ _
      rw [step_eq, Nat.cast_succ]
      change |(path k).z+ε-(path k).x^4*deriv (D.psi (path k).x) (path k).z-
        (p.z+((k:ℝ)+1)*ε)| ≤ _
      rw [show (path k).z+ε-(path k).x^4*deriv (D.psi (path k).x) (path k).z-
        (p.z+((k:ℝ)+1)*ε) = ((path k).z-(p.z+k*ε)) -
          (path k).x^4*deriv (D.psi (path k).x) (path k).z by ring]
      linarith [abs_sub ((path k).z-(p.z+k*ε)) ((path k).x^4*deriv (D.psi (path k).x) (path k).z)]
  constructor
  · intro k hk
    have H := estimate k hk
    refine ⟨H.1,H.2.1,H.2.2,(tang k hk).trans ?_⟩
    calc
      _ = ((k:ℝ)*ε)*(ε*(budget T M)^2) := by ring
      _ ≤ T*(ε*(budget T M)^2) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by ring
  · intro k L hL hk
    have hk0 : (k:ℝ)*ε ≤ T := by
      push_cast at hk
      linarith only [hk,mul_nonneg (Nat.cast_nonneg L : (0:ℝ)≤L) he.le]
    exact ClassA.window_estimate v he normal k L hL (estimate k hk0).2.2 (estimate (k+L) hk).2.2

/-- A coupled example. The quartic coefficient changes along the actual reference flow. -/
def exampleCoeff : Coeff where
  a := 1
  psi := fun _ z => Real.sin z / 8
  smooth := by unfold Function.uncurry; fun_prop
  cubic := by norm_num
  remainder := by
    intro x z hx
    simp only [deriv_const, mul_zero, add_zero]
    rw [show 4*(Real.sin z/8) = Real.sin z/2 by ring, abs_div]
    norm_num
    linarith [Real.abs_sin_le_one z]
  tangential := by
    intro x z hx
    rw [((Real.hasDerivAt_sin z).div_const 8).deriv,abs_div]
    norm_num
    linarith [Real.abs_cos_le_one z]

theorem coupled_witness (T : ℝ) (ht : 0 ≤ T) :
    ∃ ε x : ℝ, 0<ε ∧ x≠0 ∧
      (0:ℝ)^2/ε+q ε x+|Real.log (q ε x)|≤1 ∧ ε*budget T 1≤1/65536 ∧
      ∀ k : ℕ, k*ε ≤ T →
        |(orbit exampleCoeff ε ⟨x,0,0⟩ k).z-k*ε| ≤ T*ε*(budget T 1)^2 := by
  obtain ⟨ε,x,he,hx,hi,hs,_⟩ := ClassA.boundary_witness T ht
  have hh := coupled_tracking exampleCoeff T 1 ε ⟨x,0,0⟩ ht (by norm_num) he hx hi hs
  exact ⟨ε,x,he,hx,hi,hs, fun k hk => by simpa using (hh.1 k hk).2.2.2⟩

/-- Tangential position changes the transverse update, and transverse amplitude
changes the tangent update, in the same smooth loss. -/
theorem example_feedback (ε x y : ℝ) :
    (step exampleCoeff ε ⟨x,y,Real.pi/2⟩).x - (step exampleCoeff ε ⟨x,y,0⟩).x = -x^3/2 ∧
    (step exampleCoeff ε ⟨x,y,0⟩).z - ε = -x^4/8 := by
  have cz : deriv (exampleCoeff.psi x) 0 = 1/8 := by
    change deriv (fun z : ℝ => Real.sin z / 8) 0 = _
    rw [((Real.hasDerivAt_sin 0).div_const 8).deriv,Real.cos_zero]
  simp only [step_eq,ClassA.step_eq]
  dsimp only [slice,exampleCoeff]
  change _ ∧ 0+ε-x^4*deriv (exampleCoeff.psi x) 0 - ε = _
  rw [cz]
  simp [Real.sin_pi_div_two,Real.sin_zero]
  constructor <;> ring

/-- The transverse Hessian along the valley is the prescribed sharpness. -/
theorem sharpness (D : Coeff) (y z : ℝ) :
    deriv (fun u => deriv (fun v => loss D 0 v y z) u) 0 = 2+y := by
  let B := slice D z
  let F (u : ℝ) := 2+y+D.a*u+u^2*(4*D.psi u z+u*deriv (fun v => D.psi v z) u)
  have dx (u : ℝ) : deriv (fun v => loss D 0 v y z) u = F u*u := by
    have d := congrArg Point.x (step_eq D 0 ⟨u,y,z⟩)
    have h := ClassA.step_eq B 0 u y
    change u - deriv (fun v => loss D 0 v y z) u = (ClassA.step B 0 (u,y)).1 at d
    rw [h] at d
    dsimp [B,slice] at d
    dsimp [F]
    linarith
  have psi : Differentiable ℝ (fun v => D.psi v z) := B.smooth.differentiable (by simp)
  have psi' : Differentiable ℝ (deriv (fun v => D.psi v z)) :=
    (B.smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).differentiable_deriv_two
  have dF : Differentiable ℝ F := by dsimp [F]; fun_prop
  have dz := ((dF 0).hasDerivAt.mul (hasDerivAt_id (0:ℝ))).deriv
  simp_rw [dx]
  change deriv (F * id) 0 = 2+y
  simpa [F] using dz

/-- The reference satisfies both projected-flow equations with multiplier 2. -/
theorem reference_equations (z₀ t : ℝ) :
    HasDerivAt (fun _ : ℝ => (0:ℝ)) (-(-1 + 1*2/2)) t ∧
    HasDerivAt (fun τ : ℝ => z₀+τ) (-(-1+0*2/2)) t := by
  norm_num
  exact ⟨hasDerivAt_const _ _,(hasDerivAt_id t).const_add _⟩

#print axioms coupled_tracking
#print axioms coupled_witness
end EoS.Coupled

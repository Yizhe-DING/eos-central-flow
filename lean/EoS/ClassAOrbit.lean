module

public import EoS.ClassAEnvelope
public import EoS.ClassALocal

@[expose] public section
noncomputable section
namespace EoS.ClassA

theorem boundary_tracking : BoundaryStatement := by
  intro D T M ε x y ht hm he hx hinit hsmall
  let z := orbit D ε x y
  have normal (k : ℕ) : (z (k+1)).2 = (z k).2+ε*(1-q ε (z k).1/2) :=
    step_y D he.ne' _ _
  have estimate := envelope z ht hm he hx D.cubic hinit hsmall rfl normal
    (fun _ _ hn hb => coercive (D:=D) he hn hb)
    (fun _ hn hs hy => local_step (D:=D) he hn hs hy)
  refine ⟨estimate, ?_⟩
  intro k L hL hk
  have hstart : (k:ℝ)*ε ≤ T := by
    push_cast at hk
    linarith only [hk, mul_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L) he.le]
  exact window_estimate z he normal k L hL (estimate k hstart).2.2 (estimate (k+L) hk).2.2

/-- At every prescribed horizon the cubic and nonconstant quartic example
has an admissible positive step scale and an initial amplitude. -/
theorem boundary_witness (T : ℝ) (ht : 0 ≤ T) :
    ∃ ε x : ℝ, 0 < ε ∧ x ≠ 0 ∧
      (0:ℝ)^2/ε + q ε x + |Real.log (q ε x)| ≤ 1 ∧
      ε*budget T 1 ≤ 1/65536 ∧
      ∀ k : ℕ, k*ε ≤ T → |(orbit exampleCoeff ε x 0 k).2| ≤ Real.sqrt (ε*budget T 1) := by
  have hb : 0 < budget T 1 := by unfold budget; positivity
  let ε := 1/(65536*budget T 1)
  have he : 0 < ε := by dsimp [ε]; positivity
  have hx : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr he).ne'
  have hq : q ε (Real.sqrt ε) = 1 := by
    unfold q; rw [Real.sq_sqrt he.le,div_self he.ne']
  have hi : (0:ℝ)^2/ε + q ε (Real.sqrt ε) + |Real.log (q ε (Real.sqrt ε))| ≤ 1 := by simp [hq]
  have hs : ε*budget T 1 ≤ 1/65536 := by dsimp [ε]; apply le_of_eq; field_simp
  have h := boundary_tracking exampleCoeff T 1 ε (Real.sqrt ε) 0 ht (by norm_num) he hx hi hs
  exact ⟨ε,_,he,hx,hi,hs, fun k hk => (h.1 k hk).2.2⟩

end EoS.ClassA

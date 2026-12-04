module

public import EoS.SeedR2ActionEnergy
public import EoS.ClassAActionModulus

@[expose] public section
noncomputable section
namespace EoS.ClassA

theorem action_drift : ActionDriftStatement := by
  intro D T E ε x ht hE he hx
  let B := budget T (1+2*E)
  let R := Real.sqrt (ε*B)
  let L := 1024*(T+1)*B
  change ε*B ≤ 1/65536 → _
  intro hs k hk
  let z := orbit D ε x 0 k
  let H := orbitHamiltonian ε z.1 z.2
  let H₀ := frozenV (-E)
  have changeH := seed_energy_change D T E ε x ht hE he hx hs k hk
  change |H-H₀| ≤ 512*B*((k:ℝ)*ε+R) at changeH
  have large : 1+E ≤ B := seed_budget_large ht hE
  have bp : 0 < B := by linarith
  have rsmall : R ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have H0p : 0 ≤ H₀ := by
    dsimp [H₀,frozenV]; linarith [Real.exp_pos (2*(-E))]
  have H0b : H₀ ≤ B := by
    dsimp [H₀,frozenV]; linarith [Real.exp_le_one_iff.mpr (by linarith : 2*(-E) ≤ 0)]
  have tl : 0 ≤ T*B := mul_nonneg ht bp.le
  have hL0 : H₀ ≤ L := by dsimp [L]; nlinarith
  have bound := mul_le_mul_of_nonneg_left (show (k:ℝ)*ε+R ≤ T+1 by linarith)
    (show 0≤512*B by positivity)
  have hL : H ≤ L := by dsimp [L]; nlinarith only [bound,(abs_le.mp changeH).2,H0b,tl,bp]
  obtain ⟨nz,_,initial⟩ := seed_data he (by linarith : 0≤E) hx
  have znon := ((boundary_tracking D T (1+2*E) ε x 0 ht (by linarith) he nz initial hs).1 k hk).1
  have Hpos : 0 ≤ H := hamiltonian_nonneg he znon
  have modulus := levelAction_modulus Hpos H0p hL hL0
  change |levelAction H-levelAction H₀| ≤ 6*(L+1)*Real.sqrt (2*|H-H₀|)/Real.pi at modulus
  have rootb := Real.sqrt_le_sqrt (show 2*|H-H₀| ≤ 1024*B*((k:ℝ)*ε+R) by linarith)
  have coef : 0 ≤ 6*(L+1) := by linarith
  refine ⟨changeH,?_⟩
  change |levelAction H-seedAction E| ≤ _
  rw [← levelAction_entry hE]
  exact modulus.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left rootb coef) Real.pi_pos.le)

theorem action_drift_witness :
    ∃ ε x : ℝ, 0<ε ∧ |x|=Real.sqrt ε*Real.exp (-1) ∧
      ε*budget 1 (1+2*1) ≤ 1/65536 ∧
      ∀ k : ℕ, (k:ℝ)*ε ≤ 1 →
        let z := orbit exampleCoeff ε x 0 k
        let B := budget 1 (1+2*1)
        |levelAction (orbitHamiltonian ε z.1 z.2)-seedAction 1| ≤
          6*(1024*(1+1)*B+1)*Real.sqrt (1024*B*((k:ℝ)*ε+Real.sqrt (ε*B)))/Real.pi := by
  obtain ⟨ε,x,he,hx,hs,_,_⟩ := seed_witness
  exact ⟨ε,x,he,hx,hs,fun k hk =>
    (action_drift exampleCoeff 1 1 ε x (by norm_num) le_rfl he hx hs k hk).2⟩

/-- The factor multiplying the square root depends only on the fixed horizon. -/
theorem relative_action_change (T : ℝ) (ht : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Coeff) (E ε x : ℝ), 1 ≤ E → 0 < ε →
      |x| = Real.sqrt ε * Real.exp (-E) →
      let B := budget T (1+2*E)
      ε*B ≤ 1/65536 → ∀ k : ℕ, (k:ℝ)*ε ≤ T →
        let p := orbit D ε x 0 k
        |levelAction (orbitHamiltonian ε p.1 p.2)-seedAction E| ≤
          C * seedAction E * Real.sqrt ((k:ℝ)*ε+Real.sqrt (ε*B)) := by
  let c := 200 * Real.exp (512*(3*T+4))
  let a := 1024*(T+1)+1
  have cp : 0<c := by dsimp [c]; positivity
  have ap : 0<a := by dsimp [a]; positivity
  refine ⟨768*a*c*Real.sqrt c,by positivity,?_⟩
  intro D E ε x hE he hx
  let B := budget T (1+2*E)
  change ε*B ≤ 1/65536 → _
  intro hs k hk
  let v := (k:ℝ)*ε + Real.sqrt (ε*B)
  have vp : 0 ≤ v := by dsimp [v]; positivity
  have ep : 0<E := by linarith
  have bp : 0<B := by dsimp [B,budget]; positivity
  have b1 : 1 ≤ B := by linarith [seed_budget_large ht hE]
  have bc : B ≤ c*E := by
    dsimp [B,budget,c]
    nlinarith only [mul_nonneg (Real.exp_pos (512*(3*T+4))).le (sub_nonneg.mpr hE)]
  have fac : 1024*(T+1)*B+1 ≤ a*(c*E) := calc
    _ ≤ a*B := by dsimp [a]; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left bc ap.le
  have sr : Real.sqrt (1024*B*v) ≤ 32*Real.sqrt c*Real.sqrt E*Real.sqrt v := by
    rw [Real.sqrt_mul (show 0≤1024*B by positivity),Real.sqrt_mul (by norm_num : (0:ℝ)≤1024)]
    have b := Real.sqrt_le_sqrt bc
    rw [Real.sqrt_mul cp.le] at b
    have r : Real.sqrt (1024:ℝ) = 32 := by norm_num
    rw [r]
    have p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤32))
      (Real.sqrt_nonneg v)
    linarith only [p]
  have drift := (action_drift D T E ε x ht hE he hx hs k hk).2
  have h0 := (entry_action E hE).2.1
  have energy : E*Real.sqrt E ≤ seedAction E*(4*Real.pi) :=
    (div_le_iff₀ (by positivity)).mp h0
  have bound := mul_le_mul (mul_le_mul_of_nonneg_left fac (by norm_num : (0:ℝ)≤6)) sr
    (Real.sqrt_nonneg _) (show 0 ≤ 6*(a*(c*E)) by positivity)
  have send := mul_le_mul_of_nonneg_left energy
    (show 0 ≤ 192*a*c*Real.sqrt c*Real.sqrt v by positivity)
  refine drift.trans ((div_le_iff₀ Real.pi_pos).mpr ?_)
  change 6*(1024*(T+1)*B+1)*Real.sqrt (1024*B*v) ≤
    768*a*c*Real.sqrt c*seedAction E*Real.sqrt v*Real.pi
  nlinarith only [bound,send]

#print axioms relative_action_change
example : type_of% action_drift = ActionDriftStatement := rfl
#print axioms action_drift
#print axioms action_drift_witness
end EoS.ClassA

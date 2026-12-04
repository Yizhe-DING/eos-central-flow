module

public import EoS.SeedR2ActionDriftStatement
public import EoS.ClassASeed

@[expose] public section
noncomputable section
namespace EoS.ClassA

/-- This is the frozen Hamiltonian in the actual GD coordinates. -/
theorem hamiltonian_canonical {ε x y : ℝ} (he : 0 < ε) (hx : x ≠ 0) :
    orbitHamiltonian ε x y =
      (y/Real.sqrt ε)^2/2 + frozenV (Real.log (|x|/Real.sqrt ε)) := by
  let δ := Real.sqrt ε
  have hp : 0 < δ := Real.sqrt_pos.2 he
  have hsq : δ^2=ε := Real.sq_sqrt he.le
  have ha := div_pos (abs_pos.mpr hx) hp
  have qid : q ε x=(|x|/δ)^2 := by rw [div_pow,sq_abs,hsq]; rfl
  change _ = (y/δ)^2/2 + frozenV (Real.log (|x|/δ))
  unfold orbitHamiltonian frozenV
  rw [qid,Real.log_pow,div_pow,hsq,show 2*Real.log (|x|/δ) = Real.log ((|x|/δ)^2) by
    rw [Real.log_pow]; norm_num,Real.exp_log (pow_pos ha 2)]
  push_cast
  rw [← hsq]
  ring

theorem hamiltonian_nonneg {ε x y : ℝ} (he : 0 < ε) (hx : x ≠ 0) :
    0 ≤ orbitHamiltonian ε x y := by
  let Q := q ε x
  have qp : 0 < Q := div_pos (sq_pos_of_ne_zero hx) he
  have lg : Real.log Q ≤ Q/2 := by
    have qid : Q = Q/2*2 := by ring
    conv_lhs => rw [qid, Real.log_mul (by positivity) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (show 0<Q/2 by positivity),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  change 0 ≤ y^2/(2*ε)+Q/4-Real.log Q/2
  linarith [div_nonneg (sq_nonneg y) (show 0 ≤ 2*ε by positivity)]

theorem seed_budget_large {T E : ℝ} (ht : 0 ≤ T) (hE : 1 ≤ E) :
    1+E ≤ budget T (1+2*E) := by
  have lo : 1 ≤ Real.exp (512*(3*T+4)) := Real.one_le_exp (by linarith)
  unfold budget
  nlinarith only [mul_le_mul_of_nonneg_left lo (show 0≤8*(16+3*(1+2*E)) by linarith),hE]

/-- Summing absolute local increments leaves the total squared amplitude. The
normal GD update sums it exactly, giving the time and displacement factors. -/
theorem seed_energy_change (D : Coeff) (T E ε x : ℝ) (ht : 0 ≤ T) (hE : 1 ≤ E)
    (he : 0<ε) (hx : |x|=Real.sqrt ε*Real.exp (-E))
    (hs : ε*budget T (1+2*E) ≤ 1/65536) (k : ℕ) (hk : (k:ℝ)*ε ≤ T) :
    let B := budget T (1+2*E)
    let R := Real.sqrt (ε*B)
    let z := orbit D ε x 0 k
    |orbitHamiltonian ε z.1 z.2 - frozenV (-E)| ≤ 512*B*((k:ℝ)*ε+R) := by
  let B := budget T (1+2*E)
  let R := Real.sqrt (ε*B)
  let z := orbit D ε x 0
  let F (i : ℕ) := en D.a ε (z i).1 (z i).2
  let H (i : ℕ) := orbitHamiltonian ε (z i).1 (z i).2
  let Q (i : ℕ) := q ε (z i).1
  let C (i : ℕ) := D.a/2*(Q i-2)*(z i).1
  have b1 : 1 ≤ B := by linarith [seed_budget_large ht hE]
  have bp : 0 < B := by linarith
  have rp : 0 ≤ R := Real.sqrt_nonneg _
  have rs : R^2=ε*B := Real.sq_sqrt (mul_nonneg he.le bp.le)
  have rsmall : R ≤ 1/16 := by
    apply le_of_sq_le_sq _ (by norm_num)
    change ε*B ≤ _ at hs
    linarith
  obtain ⟨xz,q0,initial⟩ := seed_data he (by linarith : 0 ≤ E) hx
  have path := (boundary_tracking D T (1+2*E) ε x 0 ht (by linarith) he xz initial hs).1
  have point {i : ℕ} (hi : (i:ℝ)*ε≤T) :
      (z i).1 ≠ 0 ∧ |(z i).1| ≤ R ∧ |(z i).2| ≤ R := path i hi
  have sqbound {v : ℝ} (hv : |v| ≤ R) : v^2 ≤ ε*B := by
    have h := (sq_le_sq₀ (abs_nonneg v) rp).mpr hv
    rwa [sq_abs,rs] at h
  have qpos (i : ℕ) : 0 ≤ Q i := div_nonneg (sq_nonneg _) he.le
  have ys (i : ℕ) : (z (i+1)).2 = (z i).2 + ε*(1-Q i/2) := step_y D he.ne' _ _
  have envelope (i : ℕ) (hi : (i:ℝ)*ε≤T) :
      |F i - F 0| ≤ 192*B*(3*(i:ℝ)*ε-2*(z i).2) := by
    induction i with
    | zero => simp [z,orbit]
    | succ i ih =>
      have hi' : (i:ℝ)*ε ≤ T := by push_cast at hi; linarith
      obtain ⟨nz,xx,yy⟩ := point hi'
      have inc := local_abs_step (D := D) he nz (xx.trans rsmall) (yy.trans rsmall)
      change |F (i+1)-F i| ≤ 64*(1+Q i)*(ε+(z i).1^2+(z i).2^2) at inc
      have u : ε+(z i).1^2+(z i).2^2 ≤ 3*(ε*B) := by
        linarith only [sqbound xx,sqbound yy,mul_le_mul_of_nonneg_left b1 he.le]
      have non : 0 ≤ 64*(1+Q i) := by linarith [qpos i]
      have ustep := mul_le_mul_of_nonneg_left u non
      have triangle := abs_sub_le (F (i+1)) (F i) (F 0)
      rw [ys,Nat.cast_succ]
      nlinarith only [triangle,inc,ustep,ih hi']
  have cs (i : ℕ) (hi : (i:ℝ)*ε ≤ T) : |C i| ≤ 2*B*R := by
    obtain ⟨_,xx,_⟩ := point hi
    have qb : Q i ≤ B := (div_le_iff₀ he).mpr (by linarith only [sqbound xx])
    have qdiff : |Q i-2| ≤ 3*B := abs_le.mpr ⟨by linarith [qpos i],by linarith⟩
    change |D.a/2*(Q i-2)*(z i).1| ≤ _
    rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have p := mul_le_mul (div_le_div_of_nonneg_right D.cubic (by norm_num : (0:ℝ)≤2))
      qdiff (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2)
    have p' := mul_le_mul p xx (abs_nonneg _) (show 0 ≤ 1/2*(3*B) by positivity)
    linarith only [p',mul_nonneg bp.le rp]
  have idF (i : ℕ) : F i = 10 + 2*H i + C i := by
    unfold F H C Q en orbitHamiltonian
    ring
  have zero : H 0 = frozenV (-E) := by
    change (0:ℝ)^2/(2*ε)+q ε x/4-Real.log (q ε x)/2 = _
    rw [q0,Real.log_exp]
    unfold frozenV
    rw [show -(2*E)=2*(-E) by ring]
    ring
  have hz : (0:ℝ)*ε≤T := by simpa using ht
  have cy0 := abs_le.mp (cs 0 (by simpa using hz))
  have cyk := abs_le.mp (cs k hk)
  have ef := abs_le.mp (envelope k hk)
  rw [idF k,idF 0] at ef
  have yd := (abs_le.mp (point hk).2.2).1
  have ry := mul_le_mul_of_nonneg_left yd bp.le
  have rt : 0 ≤ B*((k:ℝ)*ε) := by positivity
  change |H k-frozenV (-E)| ≤ _
  rw [← zero,abs_le]
  constructor <;> nlinarith only [ef.1,ef.2,cy0.1,cy0.2,cyk.1,cyk.2,ry,rt,mul_nonneg bp.le rp]

#print axioms seed_energy_change
end EoS.ClassA

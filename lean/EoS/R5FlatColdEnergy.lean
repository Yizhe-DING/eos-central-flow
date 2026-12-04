module
public import EoS.R5FlatStatement

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Cold
open Real

def energy (b d p l : ℝ) := p^2/2 + EoS.R3.Action.V b d l

/-- All first-order terms cancel for the scaled Hamiltonian. This estimate
allows the signed phase and momentum errors of an arbitrary map. -/
theorem energy_step (δ b d p l Δp Δl : ℝ) (hd : 0 ≤ d) (hsmall : |2*Δl| ≤ 1) :
    let Q := exp (2*l)
    let f := b-d*Q/2
    abs (energy b d (p+Δp) (l+Δl) - energy b d p l) ≤
      |p| * |Δp-δ*f| + |f| * |Δl-δ*p| + Δp^2/2 + d*Q*Δl^2 := by
  dsimp only
  let Q := exp (2*l)
  let f := b-d*Q/2
  let r := exp (2*Δl)-1-2*Δl
  have Qp : 0 ≤ Q := (exp_pos _).le
  have rbd : |r| ≤ (2*Δl)^2 := abs_exp_sub_one_sub_id_le hsmall
  have inc : energy b d (p+Δp) (l+Δl)-energy b d p l =
      p*(Δp-δ*f) + (-f)*(Δl-δ*p) + Δp^2/2 + (d*Q/4)*r := by
    dsimp [energy,EoS.R3.Action.V,r,f,Q]
    rw [mul_add 2 l Δl,exp_add]
    ring
  rw [inc]
  calc
    _ ≤ (|p*(Δp-δ*f)| + |(-f)*(Δl-δ*p)|) + |Δp^2/2| + |(d*Q/4)*r| :=
      (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans
        (add_le_add_left (abs_add_le _ _) _)) _)
    _ ≤ _ := by
      simp only [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ Δp^2/2),
        abs_of_nonneg (by positivity : 0 ≤ d*Q/4)]
      nlinarith [mul_le_mul_of_nonneg_left rbd (by positivity : 0 ≤ d*Q/4)]

/-- The superlinear pointwise term has the special weight 1+Q. Only a
smallness condition on δ√S is needed; S can grow with the entry depth. -/
theorem weighted_energy_step (δ b d p l Δp Δl K S : ℝ)
    (hδ : 0 ≤ δ) (hK : 1 ≤ K) (hb : |b| ≤ K) (hd : 0 ≤ d) (hdK : d ≤ K)
    (hS : 1+p^2+exp (2*l) ≤ S) (small : 4*K*(δ*sqrt S) ≤ 1)
    (hP : |Δp-δ*(b-d*exp (2*l)/2)| ≤ K*δ^2*(1+exp (2*l))*sqrt S)
    (hL : |Δl-δ*p| ≤ K*δ^2*S) :
    |energy b d (p+Δp) (l+Δl)-energy b d p l| ≤
      (K+3*K^2+4*K^3)*δ^2*(1+exp (2*l))*S := by
  let Q := exp (2*l)
  let f := b-d*Q/2
  have hq : 0 ≤ Q := (exp_pos _).le
  change 1+p^2+Q ≤ S at hS
  have hk : 0 ≤ K := by linarith
  have hs : 0 ≤ S := by nlinarith [sq_nonneg p]
  have hroot := sqrt_nonneg S
  have ss := sq_sqrt hs
  have hp : |p| ≤ sqrt S := by nlinarith [sq_abs p,abs_nonneg p]
  have hf : |f| ≤ K*(1+Q) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ d*Q/2)]
    nlinarith [mul_le_mul_of_nonneg_right hdK hq,mul_nonneg hk hq]
  have small1 : δ*sqrt S ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hK (mul_nonneg hδ hroot)]
  change |Δp-δ*f| ≤ K*δ^2*(1+Q)*sqrt S at hP
  have dp : |Δp| ≤ 2*K*δ*(1+Q) := calc
    _ = |(Δp-δ*f)+δ*f| := by rw [sub_add_cancel]
    _ ≤ |Δp-δ*f| + |δ*f| := abs_add_le _ _
    _ ≤ K*δ^2*(1+Q)*sqrt S + δ*(K*(1+Q)) := by
      rw [abs_mul,abs_of_nonneg hδ]
      exact add_le_add hP (mul_le_mul_of_nonneg_left hf hδ)
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_left small1 (by positivity : 0 ≤ K*δ*(1+Q))]
  have dl : |Δl| ≤ 2*K*δ*sqrt S := calc
    _ = |(Δl-δ*p)+δ*p| := by rw [sub_add_cancel]
    _ ≤ |Δl-δ*p| + |δ*p| := abs_add_le _ _
    _ ≤ K*δ^2*S+δ*sqrt S := by
      rw [abs_mul,abs_of_nonneg hδ]
      exact add_le_add hL (mul_le_mul_of_nonneg_left hp hδ)
    _ ≤ _ := by
      rw [← ss, sqrt_sq hroot]
      nlinarith [mul_le_mul_of_nonneg_left small1 (by positivity : 0 ≤ K*δ*sqrt S),
        mul_le_mul_of_nonneg_right hK (mul_nonneg hδ hroot)]
  have lsmall : |2*Δl| ≤ 1 := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith
  have one := energy_step δ b d p l Δp Δl hd lsmall
  change _ ≤ |p| * |Δp-δ*f| + |f| * |Δl-δ*p| + Δp^2/2 + d*Q*Δl^2 at one
  apply one.trans
  have T1 := mul_le_mul hp hP (abs_nonneg _) hroot
  have T2 := mul_le_mul hf hL (abs_nonneg _) (by positivity : 0 ≤ K*(1+Q))
  have p2 := pow_le_pow_left₀ (abs_nonneg _) dp 2
  have l2 := pow_le_pow_left₀ (abs_nonneg _) dl 2
  rw [sq_abs] at p2 l2
  have pweight : 1+Q ≤ S := by nlinarith [sq_nonneg p]
  have ps := mul_le_mul_of_nonneg_left pweight (by positivity : 0 ≤ 4*K^2*δ^2*(1+Q))
  have ls := mul_le_mul_of_nonneg_left l2 (by positivity : 0 ≤ d*Q)
  have last : d*Q ≤ K*(1+Q) := by nlinarith [mul_le_mul_of_nonneg_right hdK hq]
  have lu := mul_le_mul_of_nonneg_right last (by positivity : 0 ≤ 4*K^2*δ^2*S)
  ring_nf at T1 l2 ls
  rw [ss] at T1 ls
  change _ ≤ (K+3*K^2+4*K^3)*δ^2*(1+Q)*S
  nlinarith only [T1,T2,p2,ps,ls,lu]

/-- A bound for the largest energy on a prefix uses only the sum of step
weights. In this application each weight is of size ε(1+Q). -/
theorem weighted_growth (v weight : ℕ → ℝ) (n : ℕ) (hv : 0 ≤ v 0)
    (hw : ∀ i < n, 0 ≤ weight i)
    (hstep : ∀ i < n, v (i+1) ≤ (1+weight i)*v i) :
    v n ≤ exp (∑ i ∈ Finset.range n, weight i)*v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have W := ih (fun i hi => hw i (by omega)) (fun i hi => hstep i (by omega))
    rw [Finset.sum_range_succ,exp_add]
    calc
      _ ≤ (1+weight n)*v n := hstep n (by omega)
      _ ≤ (1+weight n)*(exp (∑ i ∈ Finset.range n, weight i)*v 0) :=
        mul_le_mul_of_nonneg_left W (by linarith [hw n (by omega)])
      _ ≤ _ := by
        have h := add_one_le_exp (weight n)
        nlinarith [mul_le_mul_of_nonneg_right h
          (mul_nonneg (exp_pos (∑ i ∈ Finset.range n, weight i)).le hv)]

/-- An upper sharpness increment controls the entire intensity budget by
telescoping, without one complete oscillation or an angle coordinate. -/
theorem intensity_budget (s Q : ℕ → ℝ) {ε c B : ℝ} (hc : 0 < c) (n : ℕ)
    (hs : ∀ j < n, s (j+1)-s j ≤ B*ε-c*(ε*Q j)) :
    ∑ j ∈ Finset.range n, ε*Q j ≤ ((n:ℝ)*(B*ε)+s 0-s n)/c := by
  apply (le_div_iff₀ hc).mpr
  induction n with
  | zero => simp
  | succ n ih =>
    have H := ih (fun j hj => hs j (by omega))
    rw [Finset.sum_range_succ,Nat.cast_succ]
    nlinarith [hs n (by omega)]

#print axioms energy_step
#print axioms weighted_energy_step
#print axioms weighted_growth
#print axioms intensity_budget
end EoS.R5.Flat.Cold

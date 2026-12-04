module

public import EoS.R3ExtensionStatement
public import EoS.R3Tracking

@[expose] public section
noncomputable section
namespace EoS.R3.Extension
open EoS.Sliding (Point)
open Filter Topology
open scoped ContDiff

def multiplierError (b : ℝ → ℝ) (x : ℝ) : ℝ := (5*b x+x*deriv b x)*x^3

/-- Only used for a priori estimates; near zero the entire physical kick is used. -/
def limited (b : ℝ → ℝ) (x : ℝ) := if |multiplierError b x| ≤ 1/4 then multiplierError b x else 0

def pertStep (b A : ℝ → ℝ) (ε : ℝ) (p : Point) : Point :=
  let n := next A ε p
  let m := 1+A p.z*p.r+(A p.z*p.r)^2
  {n with x := -(m+limited b p.x)*p.x}

theorem limited_bound (b : ℝ → ℝ) (x : ℝ) : |limited b x| ≤ 1/4 := by
  unfold limited; split_ifs with h
  · exact h
  · norm_num

theorem error_near_zero {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) {slope : ℝ} (hslope : 0 < slope) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, |x| < d →
      |multiplierError b x| ≤ slope*x^2 ∧ limited b x = multiplierError b x := by
  let f (x : ℝ) := (5*b x+x*deriv b x)*x
  have hc : Continuous f := by
    have hc := hb.continuous
    have hd := hb.continuous_deriv (by simp)
    dsimp [f]; fun_prop
  have hm : Continuous (multiplierError b) := by
    have hc := hb.continuous
    have hd := hb.continuous_deriv (by simp)
    unfold multiplierError; fun_prop
  have near := (hc.abs.continuousAt.eventually_lt_const
    (by simpa [f] using hslope : |f 0| < slope)).and
    (hm.abs.continuousAt.eventually_lt_const
    (by norm_num [multiplierError] : |multiplierError b 0| < 1/4))
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨d,hd,fun x hx => ?_⟩
  have hh := h (by simpa [Real.dist_eq] using hx : dist x 0 < d)
  have he : multiplierError b x = f x*x^2 := by dsimp [multiplierError,f]; ring
  refine ⟨?_, by unfold limited; split_ifs with h; rfl; exact (h hh.2.le).elim⟩
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg x)]
  exact mul_le_mul_of_nonneg_right hh.1.le (sq_nonneg _)

theorem pert_transport (b : ℝ → ℝ) : TransportFor (pertStep b) := by
  intro A hA ε S he hS p hn hr hx hz hz' hs
  obtain ⟨_,h₁,h₂,h₃⟩ := transport hA he hS p hn hr hx hz hz' hs
  refine ⟨mul_ne_zero (neg_ne_zero.mpr ?_) hn,h₁,h₂,h₃⟩
  have hd := (abs_le.mp (limited_bound b p.x)).1
  apply ne_of_gt
  nlinarith only [sq_nonneg (A p.z*p.r+1/2), hd]

/-- At fixed valley coordinates a relative multiplier perturbation j costs
    O((ε+x²)|j|) in the corrected energy, uniformly down to tiny seeds. -/
private theorem power_change {A : ℝ → ℝ} {ε m j x r z : ℝ}
    (hA : Good A) (he : 0 < ε) (hx : x ≠ 0) (hm : 3/4 ≤ m) (hm' : m ≤ 2)
    (hj : |j| ≤ 1/4) (hr : |r| ≤ 1/8) (hz : 1/2 ≤ 1+z) :
    power A ε ⟨-(m+j)*x,r,z⟩ ≤ power A ε ⟨-m*x,r,z⟩ + 5*(ε+x^2)*|j| := by
  have hj' := abs_le.mp hj
  have hpos : 0 < m+j := by linarith
  have hmpos : 0 < m := by linarith
  have har : |A z*r| ≤ 1/4 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ A z by linarith [(hA.2 z).1])]
    exact (mul_le_mul (hA.2 z).2.1 hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  let c := (1+A z*r)/(4*(1+z))
  have hc0 : 0 ≤ c := div_nonneg (by linarith [(abs_le.mp har).1]) (by linarith)
  have hc1 : c ≤ 1 := (div_le_iff₀ (by linarith : 0 < 4*(1+z))).mpr (by linarith [(abs_le.mp har).2])
  have logform (u : ℝ) (hu : 0 < u) : Real.log ((-u*x)^2/ε) =
      2*Real.log u + Real.log (x^2/ε) := by
    rw [show (-u*x)^2/ε = u^2*(x^2/ε) by ring,
      Real.log_mul (pow_ne_zero _ hu.ne') (div_ne_zero (pow_ne_zero _ hx) he.ne'),Real.log_pow]
    norm_num
  have hid : power A ε ⟨-(m+j)*x,r,z⟩ - power A ε ⟨-m*x,r,z⟩ =
      c*(2*m+j)*j*x^2 + ε*(Real.log m-Real.log (m+j)) := by
    dsimp only [power,c]
    rw [logform _ hpos, logform _ hmpos]
    field_simp [show 1+z ≠ 0 by linarith]
    ring
  have hs := Real.log_le_sub_one_of_pos (div_pos hmpos hpos)
  rw [Real.log_div hmpos.ne' hpos.ne'] at hs
  have hdiv : m/(m+j) ≤ 1+2*|j| := (div_le_iff₀ hpos).mpr (by
    nlinarith only [mul_nonneg (abs_nonneg j) (show 0 ≤ m+j-1/2 by linarith),
      neg_abs_le j])
  have hkin : c*(2*m+j)*j ≤ 5*|j| := by
    have hh : |2*m+j| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hc0]
    have cc := mul_le_mul hc1 hh (abs_nonneg _) zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_right cc (abs_nonneg j)]
  nlinarith only [hid,mul_le_mul_of_nonneg_right hkin (sq_nonneg x),
    mul_le_mul_of_nonneg_left (show Real.log m-Real.log (m+j) ≤ 2*|j| by linarith) he.le,
    mul_nonneg he.le (abs_nonneg j)]

theorem pert_local (base : LocalEstimate) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    LocalFor (pertStep b) := by
  intro A hA T hT η hη
  obtain ⟨u,hu,_,H⟩ := base A hA T hT (η/2) (by linarith)
  obtain ⟨v,hv,V⟩ := error_near_zero hb (show 0 < η/10 by linarith)
  let S := T+4
  have hS : 4 ≤ S := by dsimp [S]; linarith
  let ρ := min (min u (v/2)) (min (1/32) (1/(64*(S+4))))
  have hρ : 0 < ρ := lt_min (lt_min hu (by positivity)) (lt_min (by norm_num) (by positivity))
  have hρu : ρ ≤ u := (min_le_left _ _).trans (min_le_left _ _)
  have hρv : ρ < v := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hρ32 : ρ ≤ 1/32 := (min_le_right _ _).trans (min_le_left _ _)
  have hρS : ρ*(S+4) ≤ 1/64 := by
    have h := (le_div_iff₀ (show 0 < 64*(S+4) by positivity)).mp
      ((min_le_right _ _).trans (min_le_right _ _) : ρ ≤ 1/(64*(S+4)))
    linarith
  refine ⟨ρ,hρ,by linarith,?_⟩
  intro ε he p hn hr hx heρ hz hz'
  have hr32 := hr.trans hρ32
  have hx32 := hx.trans hρ32
  have hρ2 : ρ^2 ≤ ρ := by nlinarith [mul_nonneg hρ.le (show 0 ≤ 1-ρ by linarith)]
  have heS : ε*S ≤ 1/64 := by
    nlinarith only [mul_le_mul_of_nonneg_right (heρ.trans hρ2) (show 0 ≤ S by linarith),hρS,hρ.le]
  have H' := H ε he p hn (hr.trans hρu) (hx.trans hρu)
    (heρ.trans (by nlinarith only [mul_self_le_mul_self hρ.le hρu])) hz hz'
  obtain ⟨_,hnr,_,hzstep⟩ := transport hA he hS p hn hr32 hx32 (by linarith)
    (by dsimp [S]; linarith) heS
  have hx2 := mul_self_le_mul_self (abs_nonneg p.x) hx32
  rw [← sq, sq_abs] at hx2
  have h₁ := mul_le_mul_of_nonneg_right hr (show 0 ≤ S+4 by linarith)
  have h₂ := mul_le_mul (h₁.trans hρS) (show ε+p.x^2 ≤ 1 by linarith)
    (show 0 ≤ ε+p.x^2 by positivity) (show (0:ℝ) ≤ 1/64 by norm_num)
  have hnz : 1/2 ≤ 1+(next A ε p).z := by linarith [(abs_le.mp (hzstep.trans h₂)).1]
  let w := A p.z*p.r
  let m := 1+w+w^2
  have hw : |w| ≤ 1/16 := by
    dsimp [w]; rw [abs_mul,abs_of_nonneg (show 0 ≤ A p.z by linarith [(hA.2 p.z).1])]
    exact (mul_le_mul (hA.2 p.z).2.1 hr32 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hm : 3/4 ≤ m := by dsimp [m]; nlinarith [sq_nonneg (w+1/2)]
  have hm' : m ≤ 2 := by
    dsimp [m]
    nlinarith only [mul_self_le_mul_self (abs_nonneg w) hw,sq_abs w,(abs_le.mp hw).2]
  have hp := power_change hA he hn hm hm' (limited_bound b p.x) hnr hnz
  change power A ε (pertStep b A ε p) ≤ power A ε (next A ε p) + _ at hp
  obtain ⟨hj,eq⟩ := V p.x (hx.trans_lt hρv)
  rw [← eq] at hj
  nlinarith only [H',hp,mul_le_mul_of_nonneg_left hj (show 0 ≤ ε+p.x^2 by positivity),
    mul_nonneg (mul_nonneg hη.le (show 0 ≤ ε+p.x^2 by positivity))
      (show 0 ≤ ε+p.r^2 by positivity)]

end EoS.R3.Extension

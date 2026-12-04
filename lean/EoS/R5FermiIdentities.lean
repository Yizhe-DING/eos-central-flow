module

public import EoS.R5FlatSharpTaylor
public import EoS.R5FlatDivision
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! F1–F5 on the domain of a Fermi chart. Derivatives in the base are read
along any scalar coordinate curve. The radial Taylor estimates are uniform
on compact parameter sets (which may include unit test directions). -/

public section
noncomputable section

namespace EoS.R5.Fermi
open Set
open scoped ContDiff

variable {B K E : Type*}
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def phi (γ : B → E) (N : B → K →L[ℝ] E) (p : B × K) := γ p.1 + N p.1 p.2

/-- F1 needs only that the translated point is in the inverse chart. -/
theorem normal_line {γ : B → E} {N : B → K →L[ℝ] E} {inv : E → B × K}
    (y : B) (ζ θ : K) (hin : inv (phi γ N (y,ζ+θ)) = (y,ζ+θ)) :
    inv (phi γ N (y,ζ) + N y θ) = (y,ζ+θ) := by
  simpa [phi, map_add, add_assoc] using hin

/-- F2 as equality of normal covectors. -/
theorem normal_covector {f : E → ℝ} {a : E} (N : K →L[ℝ] E) (ξ : K) {df : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f df (a+N ξ)) :
    fderiv ℝ (fun z => f (a+N z)) ξ = df.comp N := by
  exact (hf.comp ξ (N.hasFDerivAt.const_add a)).fderiv

/-- F4 first makes the large normal translation exactly. -/
theorem tangential_split (γ : B → E) (N : B → K →L[ℝ] E) (inv : E → B × K)
    (y : B) (ξ η : K) (τ : E) :
    inv (phi γ N (y,ξ) - (N y η+τ)) = inv (phi γ N (y,ξ-η)-τ) := by
  congr 1
  simp only [phi, map_sub]
  abel

/-- Solve the derivative equation DΦ(a,b)=τ. The maps Jt and Nt represent
the tangent and normal transposes. M is the invertible block G−Sζ. -/
theorem solve_inverse_blocks {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J R : Y →L[ℝ] E) (N : K →L[ℝ] E) (Jt : E →L[ℝ] Y) (Nt : E →L[ℝ] K)
    (M : Y ≃L[ℝ] Y) (a : Y) (b : K) (τ : E)
    (hM : ∀ a, M a = Jt (J a + R a))
    (hJN : ∀ b, Jt (N b)=0) (hNJ : ∀ a, Nt (J a)=0)
    (hNN : ∀ b, Nt (N b)=b) (hτ : Nt τ=0)
    (heq : (J a + R a) + N b = τ) :
    a = M.symm (Jt τ) ∧ b = -Nt (R a) := by
  have hj := congrArg Jt heq
  have hn := congrArg Nt heq
  rw [map_add, hJN, add_zero, ← hM] at hj
  rw [map_add, map_add, hNJ, zero_add, hNN, hτ] at hn
  exact ⟨by rw [← hj, M.symm_apply_apply], by rw [eq_neg_iff_add_eq_zero]; simpa [add_comm] using hn⟩

/-- F5 before raising indices. In base direction γ' the connection term is
⟨Nη,dN ξ⟩ and the shape correction is ⟨τ,dN ξ⟩. -/
theorem tangent_chain_rule (γ : ℝ → E) (N : ℝ → K →L[ℝ] E) (f : E → ℝ)
    (y : ℝ) (ξ η : K) (τ γ' : E) (dN : K →L[ℝ] E)
    (hγ : HasDerivAt γ γ' y) (hn : ∀ v, HasDerivAt (fun s => N s v) (dN v) y)
    (hf : HasFDerivAt f (innerSL ℝ (N y η + τ)) (γ y + N y ξ))
    (orth : inner ℝ (N y η) γ'=0) :
    deriv (fun s => f (γ s+N s ξ)) y =
      inner ℝ τ γ' + inner ℝ (N y η) (dN ξ) + inner ℝ τ (dN ξ) := by
  have h := (hf.comp_hasDerivAt y (hγ.add (hn ξ))).deriv
  calc
    _ = inner ℝ (N y η + τ) (γ' + dN ξ) := h
    _ = _ := by simp [inner_add_left, inner_add_right, orth]; ring

/-- Differentiating orthonormality gives skew symmetry of the normal
connection. It kills the pure critical square only. -/
theorem connection_skew (N : ℝ → K →L[ℝ] E) (y : ℝ) (dN : K →L[ℝ] E)
    (hn : ∀ v, HasDerivAt (fun s => N s v) (dN v) y)
    (iso : ∀ s a b, inner ℝ (N s a) (N s b) = inner ℝ a b) (a b : K) :
    inner ℝ (N y a) (dN b) + inner ℝ (dN a) (N y b) = 0 := by
  have h := ((hn a).inner ℝ (hn b)).deriv
  simpa [iso] using h.symm

/-- The entire quadratic connection term, keeping both stable contributions.
The stable block is the restriction of H. Its eigenvectors may vary freely. -/
theorem connection_quadratic (A H : K →L[ℝ] K) (s x : ℝ) (v w : K)
    (eig : H v = s • v) (skew : ∀ a b, inner ℝ (A a) b = -inner ℝ a (A b)) :
    inner ℝ (A (x • v+w)) (H (x • v+w)) =
      x * inner ℝ (A v) (H w - s • w) + inner ℝ (A w) (H w) := by
  have vv : inner ℝ (A v) v = 0 := by
    have e := skew v v
    linarith only [e, real_inner_comm (A v) v]
  have wv : inner ℝ (A w) v = -inner ℝ (A v) w := (skew w v).trans (by rw [real_inner_comm])
  simp only [map_add,map_smul,eig,inner_add_left,inner_add_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,vv,wv]
  ring

/-- The linear normal jet of any tangent test component is zero by symmetry
of the ambient Hessian and inclusion of the tangent vector in its kernel. -/
theorem morse_bott_linear_term (H : E →L[ℝ] E)
    (hs : ∀ a b, inner ℝ a (H b) = inner ℝ (H a) b)
    {tangent : E} (hk : H tangent = 0) (normal : E) :
    inner ℝ tangent (H normal)=0 := by simp [hs tangent normal, hk]

section Taylor
variable {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- F4 on each compact family of short tangential displacement rays of the
smooth inverse chart. The derivative is taken *after* the exact normal flip. -/
theorem inverse_taylor {f : ℝ × P → Z} (hf : ContDiff ℝ ∞ f) {S : Set P}
    (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ S,
      ‖f (t,p)-f (0,p)-t • fderiv ℝ f (0,p) (1,0)‖ ≤ C*t^2 := by
  open Flat.Division in
    obtain ⟨A,hA⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn
      ((remainder_smooth hf 2).continuous.continuousOn)
    refine ⟨max A 0, le_max_right .., ?_⟩
    intro t ht p hp
    have H := finite_factor hf 2 t p
    have H' : f (t,p) = f (0,p)+t • fderiv ℝ f (0,p) (1,0)+t^2 • remainder f 2 (t,p) := by
      simpa [Finset.sum_range_succ, remainder, quotient_zero] using H
    rw [H']
    have cancel (a b c : Z) : a+b+c-a-b=c := by abel
    rw [cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    have bd := (hA (t,p) ⟨ht,hp⟩).trans (le_max_left A 0)
    simpa [mul_comm] using mul_le_mul_of_nonneg_left bd (sq_nonneg t)

open EoS.R4.Action in
/-- F3, tested against any tangent direction included in the compact parameter
set. The zero and first normal jets of the projected gradient of g vanish at
the Morse–Bott valley. The linear normal jet of the tilt need not vanish. -/
theorem tangent_taylor {g h : ℝ × P → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {S : Set P} (hS : IsCompact S)
    (hz : ∀ p ∈ S, g (0,p)=0 ∧ timeJet 1 g (0,p)=0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t p, 0 ≤ t → t ≤ 1/C → p ∈ S → ∀ ε : ℝ, 0 ≤ ε →
      |g (t,p)+ε*h (t,p)-(t^2/2*timeJet 2 g (0,p)+ε*h (0,p))|
        ≤ C*(t^3 + ε*t) := by
  obtain ⟨A,hA,ga⟩ := Flat.SharpStep.compact_taylor_two hg hS
  let r (z : ℝ × P) := h z - h (0,z.2)
  have sr : ContDiff ℝ ∞ r :=
    hh.sub (hh.comp (contDiff_const.prodMk contDiff_snd))
  obtain ⟨D,hD,ha⟩ := compact_flat (g:=r) isOpen_univ hS (by simp) sr.contDiffOn 1
    (by
      intro p _ j hj
      obtain rfl : j=0 := by omega
      simp [timeJet,r])
  let C := max A D
  refine ⟨C,hA.trans (le_max_left ..),?_⟩
  intro t p ht hc hp ε he
  have ca : t ≤ 1/A := hc.trans (one_div_le_one_div_of_le (by linarith) (le_max_left ..))
  have cd : t ≤ 1/D := hc.trans (one_div_le_one_div_of_le (by linarith) (le_max_right ..))
  have gbd := ga t p ht ca hp
  rw [(hz p hp).1, (hz p hp).2] at gbd
  simp only [sub_zero, mul_zero] at gbd
  have hbd : |h (t,p)-h (0,p)| ≤ D*t := by simpa [r] using (ha t p ht cd hp).2
  calc
    _ = |(g (t,p) - t^2/2*timeJet 2 g (0,p)) + ε*(h (t,p)-h (0,p))| := by congr 1; ring
    _ ≤ _ := abs_add_le ..
    _ ≤ C*(t^3+ε*t) := by
      rw [abs_mul, abs_of_nonneg he]
      have ga' := gbd.trans (mul_le_mul_of_nonneg_right (le_max_left A D) (pow_nonneg ht 3))
      have ha' := hbd.trans (mul_le_mul_of_nonneg_right (le_max_right A D) ht)
      dsimp [C]; nlinarith [mul_le_mul_of_nonneg_left ha' he]

end Taylor

/-- An actual Euclidean tangent partial on a scalar normal line. At fixed
base its difference from the displayed F3 polynomial is exactly εx. -/
theorem cubic_tilt_example (ε x : ℝ) :
    deriv (fun y : ℝ => (2+y)*x^2/2 + ε*(y*x-y/2)) 0 - (x^2/2-ε/2) = ε*x := by
  simp (disch := fun_prop) [deriv_fun_add, deriv_fun_sub, deriv_fun_mul]
  ring

theorem no_uniform_pure_cubic (C r : ℝ) (hC : 0<C) (hr : 0<r) :
    ∃ t : ℝ, 0<t ∧ t<r ∧ C*t^3 <
      |deriv (fun y : ℝ => (2+y)*t^2/2 + t*(y*t-y/2)) 0 - (t^2/2-t/2)| := by
  let t := min (r/2) ((1/2)/C)
  have ht : 0<t := lt_min (by positivity) (by positivity)
  have htc : t*C ≤ 1/2 := (le_div_iff₀ hC).mp (min_le_right ..)
  refine ⟨t,ht,(min_le_left ..).trans_lt (by linarith),?_⟩
  rw [cubic_tilt_example, abs_of_nonneg (mul_nonneg ht.le ht.le)]
  nlinarith [mul_le_mul_of_nonneg_right htc (sq_nonneg t), sq_pos_of_pos ht]

end EoS.R5.Fermi

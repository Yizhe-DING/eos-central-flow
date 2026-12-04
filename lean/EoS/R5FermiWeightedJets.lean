module
public import EoS.R5ConeStatement
public import EoS.R5FlatDivision

/-! R5-04. Convert vanishing finite radial jets on a smooth Fermi chart to
the six estimates on its slaved cone. The signed radius grades the critical
coordinate by one, and the tilt and stable coordinates by two. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Fermi.Weighted
open Flat (Vec Pt)
open Set Flat.Division
open scoped ContDiff
variable {m q : ℕ}

abbrev State (m q : ℕ) := Pt m q × ℝ
abbrev Param (m q : ℕ) := Vec m × ℝ × ℝ × Vec (q+1)

def ray (v : Vec (q+1)) (p : ℝ × Param m q) : State m q :=
  ((p.2.1, (p.1*p.2.2.2.1) • v + p.1^2 • p.2.2.2.2), p.1^2*p.2.2.1)

theorem ray_smooth (v : Vec (q+1)) : ContDiff ℝ ∞ (ray (m:=m) v) := by
  unfold ray
  fun_prop

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- Orders are checked on the zero-radius slice only. All coefficient
derivatives of base points and all rescaled directions are genuine derivatives.
The zeroth radial remainder equals the value at zero. -/
def Vanishes (v : Vec (q+1)) (U : Set (Vec m)) (F : State m q → Z) (n : ℕ) : Prop :=
  ∀ j < n, ∀ a : Param m q, a.1∈U → remainder (F ∘ ray v) j (0,a) = 0

def box (y₀ : Vec m) (K : ℝ) : Set (Param m q) :=
  Metric.closedBall y₀ 1 ×ˢ Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Metric.closedBall 0 K

theorem box_compact (y₀ : Vec m) (K : ℝ) : IsCompact (box (q:=q) y₀ K) :=
  (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _)))

private theorem finite_zero {v : Vec (q+1)} {U : Set (Vec m)} {F : State m q → Z}
    (smooth : ContDiff ℝ ∞ F) {n : ℕ} (zeroJet : Vanishes v U F n)
    (a : Param m q) (ha : a.1 ∈ U) (t : ℝ) :
    F (ray v (t,a)) = t^n • remainder (F ∘ ray v) n (t,a) := by
  have sum : ∑ j ∈ Finset.range n, t^j • remainder (F ∘ ray v) j (0,a) = 0 :=
    Finset.sum_eq_zero (fun j hj => by rw [zeroJet j (Finset.mem_range.mp hj) a ha,smul_zero])
  simpa only [sum,zero_add,Function.comp_apply] using finite_factor (smooth.comp (ray_smooth v)) n t a

theorem uniform_radial {v : Vec (q+1)} {U : Set (Vec m)} {F : State m q → Z}
    (smooth : ContDiff ℝ ∞ F) {n : ℕ} (zeroJet : Vanishes v U F n)
    (y₀ : Vec m) (K : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, |t|≤1 → ∀ a ∈ box y₀ K, a.1∈U →
      ‖F (ray v (t,a))‖ ≤ C*|t|^n := by
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod (box_compact (q:=q) y₀ K)).exists_bound_of_continuousOn
    (f:=remainder (F ∘ ray v) n) (s:=Icc (-1:ℝ) 1 ×ˢ box y₀ K)
    ((remainder_smooth (smooth.comp (ray_smooth v)) n).continuous.continuousOn)
  refine ⟨max A 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),?_⟩
  intro t ht a ha hU
  rw [finite_zero smooth zeroJet a hU,norm_smul,Real.norm_eq_abs,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hA (t,a) ⟨abs_le.mp ht,ha⟩).trans (le_max_left ..)) (by positivity)

/-- The signed radius automatically cancels the odd cubic coefficient at
flipped arguments. The fourth derivative is only used on a compact box. -/
theorem uniform_parity {v : Vec (q+1)} {U : Set (Vec m)} {F : State m q → Z}
    (smooth : ContDiff ℝ ∞ F) (zeroJet : Vanishes v U F 3)
    (y₀ : Vec m) (K : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, |t|≤1 → ∀ a ∈ box y₀ K, a.1∈U →
      ‖F (ray v (t,a)) + F (ray v (-t,a))‖ ≤ C*t^4 := by
  let f := F ∘ ray v
  have hf := smooth.comp (ray_smooth v)
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod (box_compact (q:=q) y₀ K)).exists_bound_of_continuousOn
    (f:=remainder f 4) (s:=Icc (-1:ℝ) 1 ×ˢ box y₀ K) ((remainder_smooth hf 4).continuous.continuousOn)
  refine ⟨2*max A 1,by have := le_max_right A 1; linarith,?_⟩
  intro t ht a ha hU
  have expansion (s : ℝ) : F (ray v (s,a)) = s^3 • remainder f 3 (0,a) + s^4 • remainder f 4 (s,a) := by
    have e := finite_factor hf 4 s a
    change F (ray v (s,a)) = _ at e
    simpa [f,Finset.sum_range_succ,zeroJet 0 (by decide) a hU,
      zeroJet 1 (by decide) a hU,zeroJet 2 (by decide) a hU] using e
  have sum : F (ray v (t,a)) + F (ray v (-t,a)) =
      t^4 • (remainder f 4 (t,a) + remainder f 4 (-t,a)) := by
    rw [expansion,expansion,show (-t)^3= -(t^3) by ring, show (-t)^4=t^4 by ring,neg_smul,smul_add]
    abel
  rw [sum,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have p := hA (t,a) ⟨abs_le.mp ht,ha⟩
  have n := hA (-t,a) ⟨abs_le.mp (by simpa using ht),ha⟩
  have bd := (norm_add_le _ _).trans (add_le_add p n)
  nlinarith only [mul_le_mul_of_nonneg_left bd (show 0≤t^4 by positivity),
    mul_le_mul_of_nonneg_right (le_max_left A 1) (show 0≤t^4 by positivity)]

/-- Represent both a cone point and its flip by opposite signed radii in a
single compact parameter box. This includes zero tilt and zero radius. -/
theorem rescale (D : Flat.Data m q) {K ε : ℝ} (hK : 0≤K) {y₀ y : Vec m}
    (hy : y∈Metric.closedBall y₀ 1) {ξ : Vec (q+1)}
    (cone : Cone.InCone D K (1/2) ε y ξ) (hu : ‖D.v y‖=1) :
    let δ := Real.sqrt (Cone.scale D ε y ξ)
    0≤δ ∧ δ≤1 ∧ ∃ a : Param m q, a∈box y₀ K ∧ a.1=y ∧
      ray (D.v y) (δ,a) = ((y,ξ),ε) ∧ ray (D.v y) (-δ,a) = ((y,Cone.flip D y ξ),ε) := by
  let v := D.v y
  let x := inner ℝ v ξ
  let w := Flat.perp D y ξ
  let d := ε+x^2
  let t := Real.sqrt d
  have he := cone.2.1
  have hd : 0≤d := by dsimp [d]; positivity
  have wt : t^2=d := Real.sq_sqrt hd
  have tp : 0≤t := Real.sqrt_nonneg _
  have hx : |x| ≤ 1/2 := by
    have h := abs_real_inner_le_norm (D.v y) ξ
    rw [hu,one_mul] at h
    exact h.trans cone.1
  have dsmall : d ≤ 1 := by
    have hxx := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at hxx
    dsimp [d]
    linarith [cone.2.2.1]
  have low : x^2 ≤ d := by dsimp [d]; linarith
  have hw : ‖w‖ ≤ K*d := cone.2.2.2
  refine ⟨tp,by change t≤1; nlinarith,?_⟩
  by_cases ht : t=0
  · have dz : d=0 := by rw [←wt,ht]; norm_num
    have xz : x=0 := by nlinarith [sq_nonneg x]
    have ez : ε=0 := by dsimp [d] at dz; linarith [sq_nonneg x]
    have wz : w=0 := norm_le_zero_iff.mp (by simpa [dz] using hw)
    have zz : ξ=0 := by
      change ξ - x • v = 0 at wz
      simpa [xz] using wz
    refine ⟨(y,0,0,0),⟨hy,by norm_num,by norm_num,by simpa using hK⟩,rfl,?_,?_⟩
    · change ray v (t,(y,0,0,0)) = _
      simp [ray,ht,zz,ez]
    · change ray v (-t,(y,0,0,0)) = _
      simp [ray,ht,zz,ez,Cone.flip,Flat.perp]
  · have pt : 0<t := lt_of_le_of_ne tp (Ne.symm ht)
    have pd : 0<d := by rw [←wt]; positivity
    let a : Param m q := (y,ε/d,x/t,d⁻¹ • w)
    have ebox : ε/d ∈ Icc 0 1 := ⟨div_nonneg he pd.le,(div_le_one pd).mpr (by dsimp [d]; nlinarith [sq_nonneg x])⟩
    have xbox : x/t ∈ Icc (-1) 1 := by
      apply abs_le.mp
      rw [abs_div,abs_of_pos pt]
      apply (div_le_one pt).mpr
      nlinarith [sq_abs x,abs_nonneg x]
    have wbox : d⁻¹ • w ∈ Metric.closedBall (0:Vec (q+1)) K := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pd.le)]
      calc d⁻¹ * ‖w‖ ≤ d⁻¹ * (K*d) := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr pd.le)
           _ = K := by field_simp
    refine ⟨a,⟨hy,ebox,xbox,wbox⟩,rfl,?_,?_⟩
    · change ((y,(t*(x/t)) • v + t^2 • (d⁻¹ • w)),t^2*(ε/d)) = _
      rw [wt,smul_smul,mul_inv_cancel₀ pd.ne',one_smul,show t*(x/t)=x by field_simp,show d*(ε/d)=ε by field_simp]
      dsimp [w,Flat.perp,x,v]; abel
    · change ((y,(-t*(x/t)) • v + (-t)^2 • (d⁻¹ • w)),(-t)^2*(ε/d)) = _
      rw [neg_sq,wt,smul_smul,mul_inv_cancel₀ pd.ne',one_smul,show -t*(x/t)= -x by field_simp,show d*(ε/d)=ε by field_simp]
      unfold Cone.flip; change ((y,(-x) • v+w),ε)=((y,w-x • v),ε)
      rw [neg_smul]; congr 2; abel

#print axioms uniform_radial
#print axioms uniform_parity
#print axioms rescale
end EoS.R5.Fermi.Weighted

module

public import EoS.TwoModeGlobalStatement
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
noncomputable section
namespace EoS.TwoMode.Global
open Set Metric
open scoped NNReal

abbrev State := Fin 5 → ℝ

def field (p : State) : State :=
  ![p 2*p 0+p 3*p 1,p 3*p 0+p 4*p 1,2-(p 0)^2,-(p 0*p 1),2-(p 1)^2]

def size (p : State) : ℝ := (p 0)^2+(p 1)^2+(p 2)^2+2*(p 3)^2+(p 4)^2

theorem smooth_field : ContDiff ℝ 1 field := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [field] <;> fun_prop

private theorem size_nn (p : State) : 0 ≤ size p := by unfold size; positivity

private theorem field_bound (p : State) : ‖field p‖ ≤ 2+size p := by
  apply (pi_norm_le_iff_of_nonneg (by linarith [size_nn p])).mpr
  intro i
  have P₀ := sq_nonneg (p 0)
  have P₁ := sq_nonneg (p 1)
  have P₂ := sq_nonneg (p 2)
  have P₃ := sq_nonneg (p 3)
  have P₄ := sq_nonneg (p 4)
  fin_cases i <;> rw [Real.norm_eq_abs,abs_le] <;> dsimp [field,size] <;> constructor <;>
    nlinarith [sq_nonneg (p 0-p 2),sq_nonneg (p 0+p 2),sq_nonneg (p 1-p 3),
      sq_nonneg (p 1+p 3),sq_nonneg (p 0-p 3),sq_nonneg (p 0+p 3),
      sq_nonneg (p 1-p 4),sq_nonneg (p 1+p 4),sq_nonneg (p 0-p 1),sq_nonneg (p 0+p 1)]

def cap (R : ℝ) (p : State) : ℝ := Real.smoothTransition (R+1-size p)

private def truncated (R : ℝ) (p : State) : State := cap R p • field p

private theorem cap_nn (R : ℝ) (p : State) : 0 ≤ cap R p := Real.smoothTransition.nonneg _
private theorem cap_le (R : ℝ) (p : State) : cap R p ≤ 1 := Real.smoothTransition.le_one _

private theorem smooth_trunc (R : ℝ) : ContDiff ℝ 1 (truncated R) := by
  have h : ContDiff ℝ 1 (fun p : State => R+1-size p) := by unfold size; fun_prop
  exact ((@Real.smoothTransition.contDiff 1).comp h).smul smooth_field

private theorem bound_trunc (R : ℝ) (hR : 0≤R) (p : State) :
    ‖truncated R p‖ ≤ R+3 := by
  by_cases h : size p ≤ R+1
  · rw [truncated,norm_smul,Real.norm_eq_abs,abs_of_nonneg (cap_nn ..)]
    calc
      _ ≤ 1*(2+size p) := mul_le_mul (cap_le ..) (field_bound _) (norm_nonneg _) zero_le_one
      _ ≤ _ := by linarith
  · have c : cap R p = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [truncated,c]; linarith

private theorem trial (R T : ℝ) (hR : 0 ≤ R) (hT : 0 < T) (p : State) :
    ∃ γ : ℝ → State, γ 0=p ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt γ (truncated R (γ t)) t := by
  let L : ℝ≥0 := ⟨R+3,by linarith⟩
  let A : ℝ≥0 := ⟨(R+3)*T,by positivity⟩
  let t₀ : Icc (-T) T := ⟨0,by constructor <;> linarith⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall p (A:ℝ)) (smooth_trunc R).locallyLipschitz.locallyLipschitzOn
  have pic : IsPicardLindelof (fun _ z => truncated R z) t₀ p A 0 L K := by
    refine ⟨fun _ _ => hK,fun _ _ => continuousOn_const,fun _ _ x _ => bound_trunc R hR x,?_⟩
    simp [A,L,t₀]
    exact le_rfl
  obtain ⟨γ,h0,hd⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ,h0,fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

private theorem size_deriv {R t : ℝ} {γ : ℝ → State}
    (h : HasDerivAt γ (truncated R (γ t)) t) :
    HasDerivAt (fun u => size (γ u)) (4*cap R (γ t)*((γ t) 2+(γ t) 4)) t := by
  have d := hasDerivAt_pi.mp h
  have dQ := (((((d 0).pow 2).add ((d 1).pow 2)).add ((d 2).pow 2)).add
    (((d 3).pow 2).const_mul 2)).add ((d 4).pow 2)
  convert dQ using 1
  · rfl
  · dsimp [truncated,field]
    ring

private theorem radius_deriv {R t : ℝ} {γ : ℝ → State}
    (h : HasDerivAt γ (truncated R (γ t)) t) :
    let F := fun s => Real.sqrt (1+size (γ s))
    DifferentiableAt ℝ F t ∧ |deriv F t| ≤ 4 := by
  let z := γ t
  let r := Real.sqrt (1+size z)
  have hp : 0<1+size z := by linarith [size_nn z]
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr2 : r^2 = 1+size z := Real.sq_sqrt hp.le
  have dd := ((size_deriv h).const_add 1).sqrt hp.ne'
  refine ⟨dd.differentiableAt,?_⟩
  rw [dd.deriv]
  change |4*cap R z*(z 2+z 4)/(2*r)| ≤ 4
  have tr : |z 2+z 4| ≤ 2*r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    dsimp [size] at hr2
    nlinarith only [hr2,sq_nonneg (z 2-z 4),sq_nonneg (z 0),sq_nonneg (z 1),
      sq_nonneg (z 2),sq_nonneg (z 3),sq_nonneg (z 4)]
  rw [abs_div,abs_of_pos (by positivity : 0<2*r),abs_mul,abs_mul,abs_of_nonneg (cap_nn ..),
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (4*1)*(2*r) := by gcongr; exact cap_le _ _
    _ = _ := by ring

/-- Picard existence on an arbitrary finite window. The truncated field agrees
with the original field there by the derivative estimate on sqrt(1+size). -/
theorem finite (p : State) (T : ℝ) (hT : 0<T) :
    ∃ γ : ℝ → State, γ 0=p ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt γ (field (γ t)) t := by
  let A := Real.sqrt (1+size p)+4*T
  let R := A^2
  obtain ⟨γ,h0,hd⟩ := trial R T (sq_nonneg A) hT p
  let radius (t : ℝ) := Real.sqrt (1+size (γ t))
  have rr (t : ℝ) (ht : t ∈ Ioo (-T) T) : radius t ≤ A := by
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le (s:=Ioo (-T) T) (f:=radius)
      (fun t ht => (radius_deriv (hd t ht)).1)
      (fun t ht => by rw [Real.norm_eq_abs]; exact (radius_deriv (hd t ht)).2)
      (convex_Ioo _ _) (show (0:ℝ) ∈ Ioo (-T) T from ⟨by linarith, hT⟩) ht
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at hh
    have ini : radius 0 = Real.sqrt (1+size p) := by simp [radius,h0]
    have absT : |t| ≤ T := abs_le.mpr ⟨ht.1.le,ht.2.le⟩
    dsimp [A]
    linarith [(abs_le.mp hh).2]
  refine ⟨γ,h0,fun t ht => ?_⟩
  have h1 := mul_self_le_mul_self (Real.sqrt_nonneg (1+size (γ t))) (rr t ht)
  have sq : (radius t)^2 = 1+size (γ t) := Real.sq_sqrt (by linarith [size_nn (γ t)])
  have hsz : size (γ t) ≤ R := by dsimp [R]; nlinarith only [h1,sq]
  have c1 : cap R (γ t) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simpa [truncated,c1] using hd t ht

#print axioms finite
end EoS.TwoMode.Global

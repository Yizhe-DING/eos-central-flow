module
public import EoS.R5ConeTaylorUniform
public import EoS.R5FlatVectorCenter
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/- Target: identify the actual cubic gradient along the critical ray with
the frozen Taylor coefficients. Progress: smooth test family and fourth
order uniform error; next include stable displacement and tilt. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Critical
open Flat Flat.SharpStep Set
open scoped ContDiff
variable {m q : ℕ}

abbrev N (q : ℕ) := Vec (q+1)

def test (f : Pt m q → ℝ) (p : Pt m q × N q) :=
  dir (fun x => f (p.1.1,x)) p.1.2 p.2

theorem test_smooth {f : Pt m q → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (test f) := by
  unfold test
  simp_rw [slice_normal hf]
  have x : ContDiff ℝ ∞ (fun z : Pt m q × N q => (z.1.1,z.2)) := by fun_prop
  have v : ContDiff ℝ ∞ (fun z : Pt m q × N q => ((0 : Vec m),z.1.2)) := by fun_prop
  exact ((hf.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).comp x).clm_apply v

def radial (f : Pt m q → ℝ) (y : Vec m) (v : N q) (t : ℝ) := f (y,t • v)

def quartic (D : Flat.Data m q) (y : Vec m) :=
  (deriv^[4] (radial D.g y (D.v y))) 0 / 24

private theorem directional {F : N q → ℝ} (hf : ContDiff ℝ ∞ F) (v : N q) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (s • v)) (dir F v (t • v)) t := by
  have h := ((hf.differentiable (by simp)) (t • v)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).smul_const v)
  simpa [dir,Function.comp_def] using h

private theorem ray_test {f : Pt m q → ℝ} (hf : ContDiff ℝ ∞ f) (y : Vec m) (v : N q) (t : ℝ) :
    deriv (radial f y v) t = test f ((y,v),t • v) :=
  (directional (hf.comp (contDiff_const.prodMk contDiff_id)) v t).deriv

private theorem jets (D : Flat.Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    let v := D.v y
    let r := radial D.g y v
    deriv r 0 = 0 ∧ deriv^[2] r 0 = D.s y ∧ deriv^[3] r 0 = 6*Flat.phi D y := by
  let v := D.v y
  let g := fun x => D.g (y,x)
  let r := radial D.g y v
  have sm : ContDiff ℝ ∞ g := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have f1 : deriv r = fun t => dir g v (t • v) := funext (directional sm v · |>.deriv)
  have f2 : deriv^[2] r = fun t => dir (dir g v) v (t • v) := by
    change deriv (deriv r) = _
    rw [f1]
    exact funext (fun t => (directional (smooth_dir sm v) v t).deriv)
  have f3 : deriv^[3] r = fun t => dir (dir (dir g v) v) v (t • v) := by
    change deriv (deriv^[2] r) = _
    rw [f2]
    exact funext (fun t => (directional (smooth_dir (smooth_dir sm v) v) v t).deriv)
  change deriv r 0 = 0 ∧ deriv^[2] r 0 = D.s y ∧ deriv^[3] r 0 = _
  rw [f1,f2,f3]
  simp only [zero_smul]
  refine ⟨?_,?_,?_⟩
  · change fderiv ℝ _ _ _ = 0
    rw [← grad_pairing,(D.flat y hy).2,inner_zero_left]
  · rw [second_dir sm,← Spectrum.hessian_inner D y,Spectrum.hessian_eq D y,D.eig y hy]
    simp [v,real_inner_smul_left,D.unit y hy]
  · change fderiv ℝ (fun z => hess g z v v) 0 v = 6*(inner ℝ (cubicVector D y) v/6)
    rw [← grad_pairing]
    change inner ℝ (cubicVector D y) v = _
    ring

/-- The pure critical gradient uses the true radial fourth derivative, for
either sign of the physical normal coordinate and including x=0. -/
theorem critical_ray (D : Flat.Data m q) {S : Set (Vec m)} (hs : IsCompact S)
    (sub : S ⊆ D.openSet) (A : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ y a, 0 ≤ δ → δ ≤ 1 → y ∈ S → |a| ≤ A →
      let x := δ*a
      |test D.g ((y,D.v y),x • D.v y) -
        (D.s y*x + 3*Flat.phi D y*x^2 + 4*quartic D y*x^3)| ≤ C*δ^4 := by
  let F (z : ℝ × (Pt m q × ℝ)) := test D.g (z.2.1,(z.2.2*z.1) • z.2.1.2)
  have smF : ContDiff ℝ ∞ F := (test_smooth D.smoothG).comp (by fun_prop)
  obtain ⟨C,hC,H⟩ := compact_taylor smF ((hs.prod (isCompact_closedBall (0:N q) 1)).prod
    (isCompact_Icc (a:= -A) (b:=A))) 3
  refine ⟨C,hC,?_⟩
  intro δ y a hd h1 hy ha
  let v := D.v y
  let r := radial D.g y v
  let p := ((y,v),a)
  have hr : ContDiff ℝ ∞ r := D.smoothG.comp (contDiff_const.prodMk (contDiff_id.smul contDiff_const))
  have g : (fun t => F (t,p)) = fun t => deriv r (a*t) :=
    funext (fun t => (ray_test D.smoothG y v (a*t)).symm)
  have j (n : ℕ) : iteratedDeriv n (fun t => F (t,p)) 0 = a^n*(deriv^[n+1] r) 0 := by
    rw [g,iteratedDeriv_comp_const_mul ((hr.of_le (by simp : (n:WithTop ℕ∞)+1 ≤ ∞ )).deriv')]
    simp only [mul_zero,iteratedDeriv_eq_iterate]
    rfl
  have hmem : p ∈ (S ×ˢ Metric.closedBall 0 1) ×ˢ Icc (-A) A :=
    ⟨⟨hy,by simp [p,v,Metric.mem_closedBall,D.unit y (sub hy)]⟩,abs_le.mp ha⟩
  have est := H δ p hd h1 hmem
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,j] at est
  obtain ⟨j1,j2,j3⟩ := jets D y (sub hy)
  have j4 : (deriv^[4] r) 0 = 24*quartic D y := by unfold quartic; ring
  change |test D.g ((y,v),(δ*a) • v)-_| ≤ _
  refine Eq.trans_le (congrArg abs ?_) est
  change test D.g ((y,v),(δ*a) • v)-_ = test D.g ((y,v),(a*δ) • v)-_
  rw [mul_comm δ a]
  congr 1
  norm_num [r,v,Nat.factorial,j1,j2,j3,j4]; ring

#print axioms critical_ray
end EoS.R5.Cone.Critical

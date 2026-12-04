module

public import EoS.R3TraceBounds
public import EoS.R3KrylovGlobal

@[expose] public section
noncomputable section
namespace EoS.R3.TraceCoupling
open Krylov Krylov.Global
variable {r : ℕ} {μ : ℝ}

private def fieldμ (μ : ℝ) (p : State r) := pack ((mat p).mulVec (amp p)) (driveμ μ (amp p))
private def Q (μ : ℝ) (p : State r) := metricEnergy μ (amp p) (mat p)

private theorem smoothμ (μ : ℝ) : ContDiff ℝ 1 (@fieldμ r μ) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [fieldμ,pack,mat,amp,Matrix.mulVec,dotProduct]; fun_prop
  · simp only [fieldμ,pack,Fin.cases_succ,driveμ,drive,mass,amp]
    split_ifs <;> fun_prop

private theorem gradient (hb : 0 < beta r μ) (p : State r) :
    fderiv ℝ (Q μ) p (fieldμ μ p) = (2/beta r μ) * (mat p).trace := by
  let line (s : ℝ) := p+s • fieldμ μ p
  have dl : HasDerivAt line (fieldμ μ p) 0 := by
    simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const (fieldμ μ p)).const_add p
  have l0 : line 0=p := by simp [line]
  have da (i : Fin r) : HasDerivAt (fun s => amp (line s) i)
      ((mat (line 0)).mulVec (amp (line 0)) i) 0 := by
    rw [l0]; exact hasDerivAt_pi.mp (hasDerivAt_pi.mp dl i) 0
  have du (i j : Fin r) : HasDerivAt (fun s => mat (line s) i j)
      (driveμ μ (amp (line 0)) i j) 0 := by
    rw [l0]; exact hasDerivAt_pi.mp (hasDerivAt_pi.mp dl i) j.succ
  have sm : ContDiff ℝ 1 (@Q r μ) := by unfold Q metricEnergy energy Matrix.trace Matrix.diag amp mat; fun_prop
  have dh := (sm.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 dl
  have eq := dh.unique (metric_rate_at hb 0 da du)
  rwa [l0] at eq

theorem global_existence : TraceCoupling.ExistenceStatement := by
  intro r μ hb b M sym
  let D := 2*max 1 (beta r μ)
  have Dpos : 0<D := by dsimp [D]; linarith [le_max_left 1 (beta r μ)]
  have hs (p : State r) : size p ≤ D*Q μ p := by
    have := controls_energy (amp p) (mat p) hb
    dsimp only [size,D,Q]
    unfold energy at this
    linarith only [this]
  have hQ (p : State r) : 0 ≤ Q μ p := by
    apply nonneg_of_mul_nonneg_right _ Dpos
    exact (by dsimp [size]; positivity : 0 ≤ size p).trans (hs p)
  let C := (r:ℝ)*(1+D)/beta r μ
  have hC : 0≤C := by dsimp [C]; positivity
  have sm : ContDiff ℝ 1 (@Q r μ) := by unfold Q metricEnergy energy Matrix.trace Matrix.diag amp mat; fun_prop
  have rad {γ : ℝ → State r} {t R : ℝ} (hd : HasDerivAt γ (cut (fieldμ μ) R (γ t)) t) :
      let f := fun s => Real.sqrt (1+Q μ (γ s))
      DifferentiableAt ℝ f t ∧ |deriv f t| ≤ C := by
    let p := γ t
    let u := Real.sqrt (1+Q μ p)
    have hpos : 0 < 1+Q μ p := by linarith [hQ p]
    have hu : 0<u := Real.sqrt_pos.mpr hpos
    have hsq : u^2=1+Q μ p := Real.sq_sqrt hpos.le
    have d := (sm.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hd
    change HasDerivAt (fun s => Q μ (γ s)) ((fderiv ℝ (Q μ) p) (cap R p • fieldμ μ p)) t at d
    rw [map_smul,gradient hb p,smul_eq_mul] at d
    have dd := (d.const_add 1).sqrt hpos.ne'
    refine ⟨dd.differentiableAt,?_⟩
    rw [dd.deriv]
    have dcoord (i : Fin r) : |mat p i i| ≤ (1+D)*u := by
      have q := (coord_energy (amp p) (mat p)).2.2 i i
      have e : 2*energy (amp p) (mat p)=size p := by unfold energy size; ring
      rw [e] at q
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ (1+D)*u)).mp
      rw [sq_abs,mul_pow,hsq]
      nlinarith only [q,hs p,hQ p,Dpos.le,sq_nonneg D,
        mul_nonneg (sq_nonneg D) (hQ p),mul_nonneg Dpos.le (hQ p)]
    have tr : |(mat p).trace| ≤ r*((1+D)*u) := calc
      _ ≤ ∑ i, |mat p i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin r, (1+D)*u := Finset.sum_le_sum (fun i _ => dcoord i)
      _ = _ := by simp
    have hcap : 0≤cap R p := Real.smoothTransition.nonneg _
    have cap1 : cap R p≤1 := Real.smoothTransition.le_one _
    change |cap R p*(2/beta r μ*(mat p).trace)/(2*u)| ≤ C
    rw [abs_div,abs_of_pos (by positivity : 0<2*u),div_le_iff₀ (by positivity),
      abs_mul,abs_mul,abs_of_nonneg hcap,abs_of_nonneg (by positivity : 0 ≤ 2/beta r μ)]
    calc
      _ ≤ 1*((2/beta r μ)*(r*((1+D)*u))) :=
        mul_le_mul cap1 (mul_le_mul_of_nonneg_left tr (by positivity))
          (by positivity) zero_le_one
      _ = _ := by dsimp only [C]; ring
  obtain ⟨γ,h0,hd⟩ := TwoMode.glue_intervals (fieldμ μ) (smoothμ μ) (pack b M)
    (finite_from_radius _ (smoothμ μ) _ D C Dpos hC hQ hs rad _)
  let a (t : ℝ) := amp (γ t)
  let U (t : ℝ) := mat (γ t)
  have da (t : ℝ) (i : Fin r) : HasDerivAt (fun s => a s i) ((U t).mulVec (a t) i) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp (hd t) i) 0
  have du (t : ℝ) (i j : Fin r) : HasDerivAt (fun s => U s i j) (driveμ μ (a t) i j) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp (hd t) i) j.succ
  have a0 : a 0=b := by dsimp [a,amp]; rw [h0]; rfl
  have U0 : U 0=M := by dsimp [U,mat]; rw [h0]; rfl
  refine ⟨a,U,fun t => ⟨?_,da t,du t⟩,a0,U0⟩
  ext i j
  have dz (s : ℝ) : HasDerivAt (fun s => U s j i-U s i j) 0 s := by
    convert (du s j i).sub (du s i j) using 1
    simp [driveμ,drive,eq_comm,mul_comm]
  have eq := is_const_of_deriv_eq_zero (fun s => (dz s).differentiableAt) (fun s => (dz s).deriv) t 0
  change U t j i=U t i j
  rw [U0] at eq
  have sy := congrFun (congrFun sym.eq i) j
  change M j i=M i j at sy
  linarith

#print axioms global_existence
end EoS.R3.TraceCoupling

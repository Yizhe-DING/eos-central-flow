module

public import EoS.R5FermiAmbientMomentStatement
public import EoS.R5LifetimeObstruction

/- Target: prove the tangent component of the centered raw ambient second
   moment on actual Euclidean GD. Reuse the scalar two-cycle and compute
   the product orbit; the long-window contradiction uses ε=n⁻⁴ and L=n³. -/
public section
noncomputable section

namespace EoS.R5.FermiAmbientMoment

private theorem product_step (ε : ℝ) (p : Point) :
    gd ε p = (LifetimeObstruction.gd ε p.1,p.2+ε) := by
  obtain ⟨⟨x,y⟩,z⟩ := p
  unfold gd loss LifetimeObstruction.gd LifetimeObstruction.loss
    SeedObstruction.dx SeedObstruction.dy LifetimeObstruction.g LifetimeObstruction.h
    LifetimeObstruction.s
  simp (disch := fun_prop) [deriv_fun_add,deriv_fun_sub]

private theorem center_velocity (t : ℝ) :
    HasDerivAt (fun r : ℝ => ((center r).1.2,(center r).2)) (projectedField 0 t) t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,field,_⟩ := LifetimeObstruction.geometry
  simpa [center,projectedField,field] using
    (hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t)

private theorem legal_seed (ε : ℝ) (he : 0 < ε) : Entry ε 0 (seed ε) := by
  simp [Entry,seed,SeedObstruction.dx,LifetimeObstruction.h,Real.sq_sqrt he.le]

private theorem product_orbit (ε : ℝ) (he : 0 < ε) (k : ℕ) :
    orbit ε k = (LifetimeObstruction.cyclePoint ε k,(k:ℝ)*ε+Real.sqrt ε) := by
  have product (j : ℕ) : orbit ε j =
      (LifetimeObstruction.orbit ε 0 j,(j:ℝ)*ε+Real.sqrt ε) := by
    induction j with
    | zero => simp [orbit,seed,LifetimeObstruction.orbit,LifetimeObstruction.seed]
    | succ j ih =>
      rw [orbit,Function.iterate_succ_apply']
      change gd ε (orbit ε j) = _
      rw [ih,product_step]
      apply Prod.ext
      · change LifetimeObstruction.gd ε (LifetimeObstruction.orbit ε 0 j) = LifetimeObstruction.orbit ε 0 (j+1)
        simp [LifetimeObstruction.orbit,Function.iterate_succ_apply']
      · push_cast
        ring
  rw [product,(LifetimeObstruction.exact_cycle ε he).2.2.2 k |>.1]

private theorem exact_moment (ε : ℝ) (he : 0 < ε) (k L : ℕ) (hL : 0 < L) :
    moment ε k L = 1 := by
  have hn : (L:ℝ) ≠ 0 := by positivity
  simp [moment,product_orbit ε he,center,Real.sq_sqrt he.le,hn,he.ne']

private theorem small_window (C μ : ℝ) (hC : 0 < C) (hμ : 0 < μ) :
    ∃ ε : ℝ, ∃ L : ℕ, 0 < ε ∧ ε ≤ μ ∧ 0 < L ∧ (L:ℝ)*ε ≤ 1 ∧
      C*(Real.sqrt ε + 1/((L:ℝ)*Real.sqrt ε) + (L:ℝ)*ε) < |moment ε 0 L - prediction| := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max (1/μ) (3*C)) 1)
  have hn1 : 1 < (n:ℝ) := (le_max_right _ _).trans_lt hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hμn : 1/μ < (n:ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hn
  have hCn : 3*C < (n:ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hn
  let a := 1/(n:ℝ)
  have ha : 0 < a := one_div_pos.mpr hn0
  have ha1 : a ≤ 1 := by dsimp [a]; apply (div_le_iff₀ hn0).2; linarith
  have haμ : a < μ := by
    apply (div_lt_iff₀ hn0).2
    linarith [(div_lt_iff₀ hμ).1 hμn]
  have ha2 : a^2 ≤ a := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  have he : 0 < (a^2)^2 := by positivity
  have hL : 0 < n^3 := by exact_mod_cast (show 0 < (n:ℝ)^3 by positivity)
  have wa : ((n^3 : ℕ):ℝ)*(a^2)^2 = a := by
    push_cast; dsimp [a]; field_simp
  have wb : 1/(((n^3 : ℕ):ℝ)*a^2) = a := by
    push_cast; dsimp [a]; field_simp
  refine ⟨(a^2)^2,n^3,he,?_,hL,wa.trans_le ha1,?_⟩
  · have h := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr (ha2.trans ha1))
    nlinarith [haμ.le]
  · rw [exact_moment _ he _ _ hL,show prediction = 0 by simp [prediction,normalAxis],
      sub_zero,abs_one,Real.sqrt_sq (sq_nonneg _),wa,wb]
    calc
      C*(a^2+a+a) ≤ C*(a+a+a) := by gcongr
      _ < 1 := by
        dsimp [a]
        field_simp
        linarith

theorem ambient_moment : AmbientMomentStatement :=
  ⟨LifetimeObstruction.geometry,product_step,center_velocity,by simp [prediction,normalAxis],
    fun ε he => ⟨legal_seed ε he,product_orbit ε he,exact_moment ε he⟩,small_window⟩

example : type_of% ambient_moment = AmbientMomentStatement := rfl
#print axioms ambient_moment

end EoS.R5.FermiAmbientMoment

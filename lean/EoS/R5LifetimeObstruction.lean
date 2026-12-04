module

public import EoS.R5LifetimeObstructionStatement

/- Target: derive the stationary geometry and compare actual finite GD iterates
   with the exact two phases for arbitrarily small, strictly positive area. -/
public section
noncomputable section
namespace EoS.R5.LifetimeObstruction

open EoS.R5.SeedObstruction (Point dx dy)
open Filter Set MeasureTheory
open scoped Topology

private theorem x1 (x y : ℝ) : dx g (x,y) = s y*x := by
  unfold dx g
  simp (disch := fun_prop)
  ring

private theorem x2 (x y : ℝ) : dx (dx g) (x,y) = s y := by
  change deriv (fun v => dx g (v,y)) x = _
  simp [x1]

private theorem x3 (x y : ℝ) : dx (dx (dx g)) (x,y) = 0 := by
  change deriv (fun v => dx (dx g) (v,y)) x = _
  simp [x2]

private theorem x4 (x y : ℝ) : dx (dx (dx (dx g))) (x,y) = 0 := by
  change deriv (fun v => dx (dx (dx g)) (v,y)) x = _
  simp [x3]

private theorem y1 (x y : ℝ) : dy g (x,y) = (1+y)*x^2/2 := by
  unfold dy g s
  simp (disch := fun_prop) [deriv_fun_add]
  ring

private theorem s0 (y : ℝ) : sharp y = s y := x2 0 y

private theorem ds (y : ℝ) : deriv sharp y = 1+y := by
  rw [funext s0]; unfold s
  simp (disch := fun_prop) [deriv_fun_add]
  ring

private theorem dds (y : ℝ) : deriv (deriv sharp) y = 1 := by rw [funext ds]; simp

private theorem dh (y : ℝ) : deriv valleyH y = -1/2 := by
  unfold valleyH h
  simp

private theorem ddh (y : ℝ) : deriv (deriv valleyH) y = 0 := by rw [funext dh]; simp

private theorem b0 : b 0 = 1/2 := by norm_num [b,ds,dh]
private theorem d0 : d 0 = 1 := by norm_num [d,ds]
private theorem potential_min (v : ℝ) : 1/4 ≤ R3.Action.V (1/2) 1 v := by
  unfold R3.Action.V
  linarith [Real.add_one_le_exp (2*v)]

private theorem gd_eq (ε : ℝ) (p : Point) : gd ε p =
    (p.1-s p.2*p.1, p.2-((1+p.2)*p.1^2/2-ε/2)) := by
  rcases p with ⟨x,y⟩
  unfold gd loss dx dy g h s
  simp (disch := fun_prop) [deriv_fun_add]
  constructor <;> ring

theorem geometry : GeometryStatement := by
  have sig : sigmaSq 0 = 1 := by norm_num [sigmaSq,b0,d0]
  have F : field 0 = 0 := by norm_num [field,dh,sig,ds]
  refine ⟨?_,?_,by norm_num [s0,s],by norm_num [ds],dds 0,b0,d0,sig,
    by simp [phi,x3],by simp [psi,x4],F,?_,?_,?_,?_⟩
  · intro p
    have hx : AnalyticAt ℝ (fun v : Point => v.1) p := analyticAt_fst
    have hy : AnalyticAt ℝ (fun v : Point => v.2) p := analyticAt_snd
    have sp : 0 < s p.2 := by unfold s; nlinarith [sq_nonneg (p.2+1)]
    refine ⟨?_,?_,?_,?_⟩
    · unfold g s; fun_prop
    · unfold h; fun_prop
    · unfold g; positivity
    · simp [g,sp.ne']
  · intro y
    have xy : dx (dy g) (0,y) = 0 := by
      change deriv (fun v => dy g (v,y)) 0 = _; simp [y1]
    have yx : dy (dx g) (0,y) = 0 := by
      change deriv (fun v => dx g (0,v)) y = _; simp [x1]
    have yy : dy (dy g) (0,y) = 0 := by
      change deriv (fun v => dy g (0,v)) y = _; simp [y1]
    refine ⟨by simp [x1],by simp [y1],xy,yx,yy,s0 _,?_,?_⟩
    · rw [s0]; unfold s; nlinarith [sq_nonneg (y+1)]
    · simp [dx,h]
  · norm_num [kappa,sig,d0,dds,phi,psi,x4,x3,ddh,F]
  · intro t; simpa [F] using hasDerivAt_const t (0:ℝ)
  · norm_num [b0,d0,R3.Action.V]
  · simpa only [b0,d0] using potential_min

private theorem energy_eq (ε E : ℝ) (he : 0<ε) :
    initialEnergy ε E = E/2 + Real.exp (-2*E)/4 := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr he
  unfold initialEnergy seed
  dsimp only
  rw [abs_of_pos (mul_pos hs (Real.exp_pos _)),mul_div_cancel_left₀ _ hs.ne',Real.log_exp,b0,d0,s0]
  unfold s R3.Action.V
  ring_nf

private theorem cycle_eq (ε : ℝ) (he : 0 < ε) (k : ℕ) :
    orbit ε 0 k = cyclePoint ε k := by
  induction k with
  | zero => simp [orbit,seed,cyclePoint]
  | succ k ih =>
    rw [orbit,Function.iterate_succ_apply']
    change gd ε (orbit ε 0 k) = _
    rw [ih,gd_eq]
    have sign_sq : ((-1:ℝ)^k)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
    change (_,_) = (_,_)
    apply Prod.ext
    · dsimp [cyclePoint,s]; rw [pow_succ]; ring
    · dsimp [cyclePoint]; rw [mul_pow,sign_sq,Real.sq_sqrt he.le]; ring

private def span (H : ℝ) := R3.Action.radius (2*H)
private def density (H v : ℝ) := Real.sqrt (2*(H-R3.Action.V (1/2) 1 v))
private def envelope (H : ℝ) := 2*span H*Real.sqrt (2*(H-1/4))/Real.pi
private def seedH (E : ℝ) := E/2 + Real.exp (-2*E)/4

private theorem area_integral (H : ℝ) : R3.Action.area (1/2) 1 H =
    (∫ v in -(span H)..span H, density H v) / Real.pi := by
  unfold R3.Action.area R3.Action.center span density
  norm_num
  ring_nf

private theorem span_pos (H : ℝ) : 0 < span H := by
  unfold span R3.Action.radius; positivity

private theorem area_bounds (H : ℝ) : R3.Action.area (1/2) 1 H ≤ envelope H := by
  have cmp (v : ℝ) : density H v ≤ Real.sqrt (2*(H-1/4)) := by
    apply Real.sqrt_le_sqrt; linarith [potential_min v]
  have hc : Continuous (density H) := by unfold density R3.Action.V; fun_prop
  have lt := intervalIntegral.integral_mono_on (μ:=volume) (a:= -(span H)) (b:=span H)
    (by linarith [span_pos H]) (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (fun v _ => cmp v)
  rw [intervalIntegral.integral_const] at lt
  rw [area_integral,envelope]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  simpa only [smul_eq_mul,sub_neg_eq_add,← two_mul] using lt

private theorem area_positive (H : ℝ) (hH : 1/4 < H) : 0 < R3.Action.area (1/2) 1 H := by
  rw [area_integral]
  apply div_pos _ Real.pi_pos
  apply intervalIntegral.integral_pos (by linarith [span_pos H]) (by
    apply Continuous.continuousOn; unfold R3.Action.V; fun_prop)
    (fun _ _ => Real.sqrt_nonneg _)
  refine ⟨0,⟨by linarith [span_pos H],(span_pos H).le⟩,?_⟩
  apply Real.sqrt_pos.mpr
  norm_num [R3.Action.V]
  linarith

private theorem area_min : R3.Action.area (1/2) 1 (1/4) = 0 := by
  rw [area_integral]
  have hz : density (1/4) = fun _ => 0 := by
    funext v
    exact Real.sqrt_eq_zero_of_nonpos (by linarith [potential_min v])
  rw [hz]; simp

theorem exact_cycle : ExactCycleStatement := by
  intro ε he
  refine ⟨by simp [seed],by norm_num [energy_eq ε 0 he],?_,?_⟩
  · simpa [initialArea,b0,d0,energy_eq ε 0 he] using area_min
  · intro k
    refine ⟨cycle_eq ε he k,?_⟩
    rw [cycle_eq ε he]
    simp [cyclePoint,abs_mul,abs_pow]

private theorem gd_cont (ε : ℝ) : Continuous (gd ε) := by
  simp_rw [funext (gd_eq ε)]
  unfold s
  fun_prop

private theorem orbit_cont (ε : ℝ) (k : ℕ) : Continuous (fun E => orbit ε E k) :=
  ((gd_cont ε).iterate k).comp (by unfold seed; fun_prop : Continuous (seed ε))

theorem finite_horizon : FiniteHorizonStatement := by
  intro ε η α he hη hα N
  let err (k : ℕ) (E : ℝ) := |(orbit ε E k).1 - (cyclePoint ε k).1| + |(orbit ε E k).2|
  have small (k : ℕ) : ∀ᶠ E in 𝓝 (0:ℝ), err k E < η := by
    have hc : Continuous (err k) := by
      unfold err
      exact (((orbit_cont ε k).fst.sub continuous_const).abs).add (orbit_cont ε k).snd.abs
    apply hc.continuousAt.eventually_lt continuousAt_const
    simpa [err,cycle_eq ε he,cyclePoint] using hη
  have hs : ∀ᶠ E in 𝓝 (0:ℝ), ∀ k ∈ Finset.range (N+1), err k E < η :=
    (eventually_all_finset _).mpr fun k _ => small k
  have env_cont : Continuous (fun E => envelope (seedH E)) := by
    unfold envelope seedH span R3.Action.radius
    fun_prop
  have hen : ∀ᶠ E in 𝓝 (0:ℝ), envelope (seedH E) < α := by
    apply env_cont.continuousAt.eventually_lt continuousAt_const
    simpa [seedH,envelope] using hα
  have upper : ∀ᶠ E in 𝓝 (0:ℝ), E < α := eventually_lt_nhds hα
  have good := (hs.and (hen.and upper)).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _)
  obtain ⟨E,⟨steps,env,eα⟩,e⟩ := (good.and self_mem_nhdsWithin).exists
  have ep : 0 < E := e
  have strict : 1/4 < seedH E := by
    unfold seedH
    linarith [Real.add_one_lt_exp (show -2*E ≠ 0 by nlinarith)]
  have en : initialEnergy ε E = seedH E := energy_eq ε E he
  have ar : initialArea ε E = R3.Action.area (1/2) 1 (seedH E) := by rw [initialArea,b0,d0,en]
  refine ⟨E,ep,eα,mul_pos (Real.sqrt_pos.mpr he) (Real.exp_pos _),?_,en,en ▸ strict,
    ar ▸ area_positive _ strict,ar ▸ (area_bounds _).trans_lt env,?_⟩
  · change Real.sqrt ε * Real.exp (-E) < Real.sqrt ε
    exact mul_lt_of_lt_one_right (Real.sqrt_pos.mpr he) (Real.exp_lt_one_iff.mpr (by linarith))
  · intro k hk; exact steps k (Finset.mem_range.mpr (by omega))

example : type_of% geometry = GeometryStatement := rfl
example : type_of% exact_cycle = ExactCycleStatement := rfl
example : type_of% finite_horizon = FiniteHorizonStatement := rfl
#print axioms geometry
#print axioms exact_cycle
#print axioms finite_horizon

end EoS.R5.LifetimeObstruction

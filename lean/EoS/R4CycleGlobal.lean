module

public import EoS.R4CycleEntry
public import EoS.R4CycleBranchChecks

@[expose] public section
noncomputable section
namespace EoS.R4.Branch
open Set Filter Topology

private theorem fixed_flow {D : Data} (h : OneDim D) (hn : normalH D 0<0)
    (T : ℝ) : Flow D T (fun _ => 0) := by
  have E : (fun z : ℝ => D.h (0,z))=fun _ => D.h (0,0) := by
    funext z; simpa [loss] using h 1 0 0 z
  intro t _
  exact ⟨by simpa [speed,E] using hasDerivAt_const t (0:ℝ),hn⟩

private theorem orbit_plane {D : Data} (h : OneDim D) (ε x : ℝ) (k : ℕ) :
    let p := (planar D ε)^[k] (x,0)
    orbit D ε x 0 k=⟨p.1,p.2,0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [orbit,ih,Function.iterate_succ_apply']
    let p := (planar D ε)^[k] (x,0)
    have E : loss D ε p.1 p.2=fun _ => loss D ε p.1 p.2 0 := funext (h ε p.1 p.2)
    have zz : (gd D ε ⟨p.1,p.2,0⟩).z=0 := by
      change 0-deriv (loss D ε p.1 p.2) 0=0
      rw [E]; simp
    exact congrArg (fun z => (⟨(planar D ε p).1,(planar D ε p).2,z⟩ : Point)) zz

/-- Bounded-seed capture reduces to a fixed-radius basin in scaled coordinates.
The entrance time is uniform over the seed interval and all small step sizes. -/
theorem cycles_of_capture (capture : CaptureStatement) : CycleStatement := by
  intro D dim hn M hm
  by_cases hk : kappa D 0<0
  swap
  · obtain ⟨μ,hμ,H⟩ := cycle_linear D dim hn
    refine ⟨μ,hμ,?_⟩
    intro ε he he'
    obtain ⟨p,distinct,cyc,lin⟩ := H ε he he'
    exact ⟨p,planar D ε p,Ne.symm distinct,rfl,cyc,lin,fun h => (hk h).elim⟩
  obtain ⟨ρ,μ,bρ,bμ,H⟩ := capture D dim hn hk
  obtain ⟨γ,α,hγ,hα,gap⟩ := small_physical D hn ρ bρ
  have hb : 0<beta D 0 := div_pos (neg_pos.mpr hn) (R4.slope_pos D _)
  obtain ⟨N,bound⟩ := (isCompact_Icc (α:=ℝ) (a:=0) (b:=M)).bddAbove_image (seed_smooth D hb).continuousOn
  have decay : Tendsto (fun t : ℝ => (max 1 N)*Real.exp (kappa D 0*t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hk)).const_mul (max 1 N)
  obtain ⟨L,after⟩ := eventually_atTop.1 (decay.eventually (Iio_mem_nhds (show (0:ℝ)<γ/2 by positivity)))
  let t := max 0 L
  let T := t+1
  have ht : 0≤t := le_max_left _ _
  have hT : 0≤T := by dsimp [T]; linarith
  obtain ⟨C,m,hC,hm',est⟩ := nonzero_rate_of_compactJet compact_jet D T (fun _ => 0) hT (fixed_flow dim hn T) M hm
  let w := min α (γ/2)
  have hw : 0<w := lt_min hα (by positivity)
  refine ⟨min (min μ m) (min 1 ((w/C)^2)),lt_min (lt_min bμ hm') (lt_min zero_lt_one (sq_pos_of_pos (div_pos hw hC))),?_⟩
  intro ε he hem
  obtain ⟨p,distinct,cyc,lin,attract⟩ := H ε he ((le_min_iff.mp (le_min_iff.mp hem).1).1)
  refine ⟨p,planar D ε p,Ne.symm distinct,rfl,cyc,⟨lin.1,fun _ => lin.2,fun hp => (not_lt_of_ge hk.le hp).elim⟩,?_⟩
  intro _ E x hE hEM hx
  let n := ⌈t/ε⌉₊
  let time := (n:ℝ)*ε
  have low : t≤time := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have high : time≤T := by
    have H := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg ht he.le)).le he.le
    rw [add_mul,div_mul_cancel₀ _ he.ne',one_mul] at H
    exact H.trans (add_le_add_right (le_min_iff.mp (le_min_iff.mp hem).2).1 t)
  let q := (planar D ε)^[n] (x,0)
  have res := est ε E x he (le_min_iff.mp (le_min_iff.mp hem).1).2 hE hEM hx n high
  simp only [orbit_plane dim] at res
  have err := res.2
  change |q.2| + max |(0:ℝ)-0| |physical D ε ⟨q.1,q.2,0⟩ -
    physical D ε ⟨x,0,0⟩ * factor D (fun _ => 0) time| ≤ C*Real.sqrt ε at err
  have small : C*Real.sqrt ε ≤ w := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (Real.sqrt_le_iff.mpr ⟨(div_pos hw hC).le,(le_min_iff.mp (le_min_iff.mp hem).2).2⟩)
  have far := after time ((le_max_right _ _).trans low)
  change max 1 N*Real.exp (kappa D 0*time)<γ/2 at far
  have init := bound (mem_image_of_mem _ (show E∈Icc 0 M from ⟨hE,hEM⟩))
  have before : physical D ε ⟨x,0,0⟩ * factor D (fun _ => 0) time ≤ γ/2 := by
    rw [initial_area he hx]; unfold factor; simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    rw [mul_comm time]; exact (mul_le_mul_of_nonneg_right (init.trans (le_max_right _ _)) (Real.exp_pos _).le).trans far.le
  let a := physical D ε ⟨q.1,q.2,0⟩
  let b := physical D ε ⟨x,0,0⟩ * factor D (fun _ => 0) time
  change |q.2|+max |(0:ℝ)-0| |a-b| ≤ _ at err
  have rad : |q.2|≤α := by linarith only [err,small,min_le_left α (γ/2),le_max_right |(0:ℝ)-0| |a-b|,abs_nonneg (a-b)]
  have bmax := le_max_right |(0:ℝ)-0| |a-b|
  have act : a≤γ := by
    change b≤γ/2 at before
    linarith only [err,small,min_le_right α (γ/2),bmax,abs_nonneg q.2,le_abs_self (a-b),before]
  have entry := gap ε q.1 q.2 he res.1 rad act
  apply (tendsto_add_atTop_iff_nat n).mp
  simpa only [Function.iterate_add_apply] using attract q.1 q.2 entry

end EoS.R4.Branch

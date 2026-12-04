module

public import EoS.R4Examples
public import EoS.R4ActionPolynomial
public import EoS.R4ColdResult
public import EoS.R4CycleChecks
public import EoS.R4CycleFinal
public import EoS.R4OffSheet
public import EoS.R4Barrier
public import EoS.R4Noise
public import EoS.R4NoisePosition
public import EoS.R4ExitSharpFinal
public import EoS.R4Matched
public import EoS.R4LargeArea
public import EoS.R4GaussianIID
public import EoS.R4GaussianConvergence

public section
namespace EoS.Checks

example : type_of% R4.Gauss.gaussian_iid_law = R4.Gauss.GaussianIIDLaw := rfl
example : type_of% R4.Gauss.gaussian_weak_law = R4.Gauss.GaussianWeakLaw := rfl
example : type_of% R4.Gauss.gaussian_convergence = R4.Gauss.GaussianConvergence := rfl
example : type_of% R4.Gauss.sliding_weak_law = R4.Gauss.SlidingNoiseLaw := rfl
example : type_of% R4.Gauss.sliding_witness = R4.Gauss.GaussianSlidingWitness := rfl
example : type_of% R4.Gauss.compact_gaussian_jet = R4.Gauss.CompactGaussianJet := rfl
example : type_of% R4.Gaussian.square_transition = R4.Gaussian.SquareStatement := rfl
example : type_of% R4.Gauss.score_transition = R4.Gauss.ScoreTransition := rfl

example : type_of% R4.Exit.sharp_lifetime = R4.Exit.SharpLifetimeStatement := rfl
example : type_of% R4.Exit.band_endpoints = R4.Exit.BandEndpoints := rfl
example : type_of% R4.large_area = R4.LargeAreaStatement := rfl
example : type_of% R4.matched = R4.MatchedStatement := rfl
example : type_of% R4.NoisyAction.weak_position_law = R4.NoisyAction.WeakPositionLaw := rfl
example : type_of% R4.free_jets = R4.FreeJetsStatement := rfl
example : type_of% R4.tracking = R4.TrackingStatement := rfl
example : type_of% R4.joint_rate = R4.BoundedRateStatement := rfl
example : type_of% R4.action_drift = R4.DriftStatement := rfl
example : type_of% R4.off_sheet_drift = R4.OffSheetStatement := rfl
example : type_of% R4.compact_jet = R4.CompactJet := rfl
example : type_of% R4.raw_pair_jets = R4.RawPairJets := rfl
example : type_of% R4.pair_action_jet = R4.PairActionJet := rfl
example : type_of% R4.moving_corrector = R4.MovingStatement := rfl
example : type_of% R4.Action.homological = R4.Action.HomologicalStatement := rfl
example : type_of% R4.Action.polynomial_local = R4.Action.LocalStatement := rfl
example : type_of% R4.Action.polynomial_drift = R4.Action.PolynomialDriftStatement := rfl
example : type_of% R4.Cold.cold_local = R4.ColdLocalStatement := rfl
example : type_of% R4.disk_mean = R4.DiskMeanStatement := rfl
example : type_of% R4.flip_cubic = R4.FlipStatement := rfl
example : type_of% R4.tangent_div = R4.TangentDivStatement := rfl
example : type_of% R4.berthier_coefficient = R4.BerthierCoefficientStatement := rfl
example : type_of% R4.log_jacobian_correction = R4.LogJacobianCorrectionStatement := rfl
example : type_of% R4.Branch.branch = R4.CycleBranchStatement := rfl
example : type_of% R4.Branch.cycle_linear = R4.CycleLinearStatement := rfl
example : type_of% R4.Branch.capture = R4.Branch.CaptureStatement := rfl
example : type_of% R4.Branch.cycles = R4.CycleStatement := rfl
example : type_of% R4.Cycle.even_cycle = R4.Cycle.EvenCycleStatement := rfl
example : type_of% R4.Exit.lifetime = R4.Exit.LifetimeStatement := rfl
example : type_of% R4.Exit.lifetime_lower = R4.Exit.LowerStatement := rfl
example : type_of% R4.Exit.lifetime_upper = R4.Exit.UpperStatement := rfl
example : type_of% R4.NoisyAction.weak_action_law = R4.NoisyAction.WeakActionLaw := rfl
example : type_of% R4.NoisyAction.sharp_weak_law = R4.NoisyAction.SharpWeakLaw := rfl
example : type_of% R4.Noise.weak_noise_delay = R4.Noise.WeakNoiseDelay := rfl
example : type_of% R4.Barrier.frozen_moment_law = R4.Barrier.FrozenMomentLaw := rfl
example : type_of% R4.typical_gd = R4.TypicalGDStatement := rfl

#print axioms R4.Gauss.gaussian_iid_law
#print axioms R4.Gauss.jointExit_iid
#print axioms R4.Gauss.gaussian_weak_law
#print axioms R4.Gauss.gaussian_convergence
#print axioms R4.Gauss.sliding_weak_law
#print axioms R4.Gauss.sliding_witness
#print axioms R4.Gauss.compact_gaussian_jet
#print axioms R4.Gaussian.square_transition
#print axioms R4.Gauss.score_transition
#print axioms R4.Gauss.measurable_shiftedExit
#print axioms R4.Gauss.risk_iteration
#print axioms R4.Gauss.sliding_raw_bridge
#print axioms R4.Gauss.gauss_rate
#print axioms R4.Exit.sharp_lifetime
#print axioms R4.Exit.sharp_witness
#print axioms R4.Exit.band_endpoints
#print axioms R4.Exit.sharp_tail
#print axioms R4.large_area
#print axioms R4.matched
#print axioms R4.matched_instance
#print axioms R4.NoisyAction.weak_position_law
#print axioms R4.free_jets
#print axioms R4.tracking
#print axioms R4.joint_rate
#print axioms R4.action_drift
#print axioms R4.off_sheet_drift
#print axioms R4.compact_jet
#print axioms R4.raw_pair_jets
#print axioms R4.pair_action_jet
#print axioms R4.moving_corrector
#print axioms R4.Action.homological
#print axioms R4.Action.polynomial_local
#print axioms R4.Action.polynomial_drift
#print axioms R4.Cold.cold_local
#print axioms R4.disk_mean
#print axioms R4.flip_cubic
#print axioms R4.tangent_div
#print axioms R4.berthier_coefficient
#print axioms R4.log_jacobian_correction
#print axioms R4.Branch.branch
#print axioms R4.Branch.cycle_linear
#print axioms R4.Branch.capture
#print axioms R4.Branch.cycles
#print axioms R4.Cycle.even_cycle
#print axioms R4.Exit.lifetime
#print axioms R4.Exit.lifetime_lower
#print axioms R4.Exit.lifetime_upper
#print axioms R4.NoisyAction.weak_action_law
#print axioms R4.NoisyAction.sharp_weak_law
#print axioms R4.Noise.weak_noise_delay
#print axioms R4.Barrier.frozen_moment_law
#print axioms R4.typical_gd
#print axioms R4.moving_inclusion
#print axioms R4.sliding_member
#print axioms R4.confinement_member
#print axioms R4.named_signs
#print axioms R4.disk_witness
#print axioms R4.frame_witness
#print axioms R4.centre_counterexample
#print axioms R4.Branch.det_limit
#print axioms R4.Branch.witnesses
#print axioms R4.Branch.cubic_capture_witness
#print axioms R4.Branch.centre_hessian
#print axioms R4.Branch.small_physical
#print axioms R4.Cycle.gd_eq
#print axioms R4.lifetime_witness
#print axioms R4.signed_cycles
#print axioms R4.compact_tube
#print axioms R4.NoisyAction.risk_is_exit_probability
#print axioms R4.NoisyAction.sublinear_noise_preserves_action
#print axioms R4.NoisyAction.sharp_instance
#print axioms R4.NoisyAction.sharp_is_A3
#print axioms R4.NoisyAction.raw_path_coupling
#print axioms R4.NoisyAction.weak_action_instance
#print axioms R4.Noise.weak_noise_instance
#print axioms R4.Barrier.frozen_instance

/-- A mixed, sliding loss with all five free jets nonzero, a nonzero seed
    and a full unit slow-time window. The same GD orbit realizes A2 and A3. -/
theorem mixed_seed : ∃ D : R4.Data, D.φ (0,0)=1 ∧ D.ψ (0,0)=1 ∧
    R4.rr D.s 0=1 ∧ R4.rr D.h 0=1 ∧ R4.speed D 0=1 ∧ ∃ C μ : ℝ, 0<C ∧ 0<μ ∧
    ∀ ε : ℝ, 0<ε → ε≤μ → ∀ k : ℕ, (k:ℝ)*ε≤1 →
      let x := Real.sqrt ε*Real.exp (-1)
      let Y := fun t : ℝ => 1*t
      let p := R4.orbit D ε x (Y 0) k
      |p.r|+max |p.z-Y ((k:ℝ)*ε)|
        |R4.physical D ε p-R4.physical D ε ⟨x,0,Y 0⟩*R4.factor D Y ((k:ℝ)*ε)| ≤
        C*Real.sqrt ε := by
  obtain ⟨D,hY,hφ,hψ,_,_,hs,hh,_,hv,_⟩ := R4.free_jets 1 1 1 1 1
  obtain ⟨C,μ,hC,hμ,law⟩ := R4.joint_rate D 1 _ zero_le_one (hY 1) 1 zero_le_one
  refine ⟨D,hφ,hψ,hs,hh,hv,C,μ,hC,hμ,?_⟩
  intro ε hε hsmall k ht
  exact law ε 1 _ hε hsmall zero_le_one le_rfl (abs_of_pos (mul_pos (Real.sqrt_pos.2 hε) (Real.exp_pos _))) k ht

#print axioms Checks.mixed_seed

example : Filter.Tendsto (fun H : ℝ => R3.Action.area 1 1 H/(H*Real.sqrt H))
    Filter.atTop (nhds (2*Real.sqrt 2/(3*Real.pi*1))) :=
  R4.large_area.2 1 1 zero_lt_one zero_lt_one

end EoS.Checks

module

public import EoS.R3Witnesses
public import EoS.R3Boundary
public import EoS.R3Adiabatic
public import EoS.R3ExtensionGeometry
public import EoS.R3ColdAction
public import EoS.R3ConfDrift
public import EoS.R3QuarticSeparation
public import EoS.NoiseR3Gaussian
public import EoS.R3KrylovResult
public import EoS.R3KrylovTypical
public import EoS.R3KrylovGlobal
public import EoS.R3TraceGlobal
public import EoS.R3TraceBounds
public import EoS.R3DoubleTracking

public section
namespace EoS.Checks

example : type_of% R3.local_estimate = R3.LocalEstimate := rfl
example : type_of% R3.boundary_tracking = R3.TrackingStatement := rfl

example : type_of% R3.Extension.extension_geometry = R3.Extension.ExtensionGeometryStatement := rfl
example : type_of% R3.Extension.extension_tracking = R3.Extension.ExtensionStatement := rfl
example : type_of% R3.Extension.extension_adiabatic = R3.Extension.ExtensionActionStatement := rfl

example : type_of% R3.Action.scaling = R3.Action.ScalingStatement := rfl
example : type_of% R3.Action.original_step = R3.Action.OriginalStepStatement := rfl
example : type_of% R3.Action.normalized_jacobian = R3.Action.JacobianStatement := rfl
example : type_of% R3.Action.chart = R3.Action.ChartStatement := rfl
example : type_of% R3.Action.circle_primitive_smooth = R3.Action.CircleStatement := rfl
example : type_of% R3.Action.differential_corrector = R3.Action.DifferentialCorrector := rfl
example : type_of% R3.Action.universal_of_differential = R3.Action.TaylorCorrectorStatement := rfl
example : type_of% R3.Action.adiabatic_of_universalCorrector = R3.Action.AveragingImplicationStatement := rfl
example : type_of% R3.Action.adiabatic = R3.Action.AdiabaticStatement := rfl
example : type_of% R3.Action.conf_compact = R3.Action.ConfCompactStatement := rfl
example : type_of% R3.Action.confinement_local = R3.Action.ConfLocalStatement := rfl
example : type_of% R3.Action.confinement_drift = R3.Action.ConfinementDriftStatement := rfl
example : type_of% R3.Action.cold_step = R3.Action.ColdStepStatement := rfl
example : type_of% R3.Action.cold_sequence = R3.Action.ColdSequenceStatement := rfl
example : type_of% R3.Action.area_coercive = R3.Action.AreaCoerciveStatement := rfl
example : type_of% R3.Action.quartic_local = R3.Action.QuarticLocalStatement := rfl
example : type_of% R3.Action.quartic_drift = R3.Action.QuarticDriftStatement := rfl
example : type_of% R3.Action.quartic_separation = R3.Action.QuarticSeparationStatement := rfl
example : type_of% R3.Action.slow_equations = R3.Action.SlowEquationsStatement := rfl

example : type_of% NoiseR3.trapping = NoiseR3.TrappingStatement := rfl
example : type_of% NoiseR3.block_separation = NoiseR3.BlockStatement := rfl
example : type_of% NoiseR3.logarithmic_scale = NoiseR3.ScaleStatement := rfl
example : type_of% NoiseR3.gaussian_separation = NoiseR3.GaussianStatement := rfl

example : type_of% R3.Krylov.determinant_law = R3.Krylov.DeterminantStatement := rfl
example : type_of% R3.Krylov.energy_law = R3.Krylov.EnergyStatement := rfl
example : type_of% R3.Krylov.conservation = R3.Krylov.ConservationStatement := rfl
example : type_of% R3.Krylov.bounded_average = R3.Krylov.BoundedAverageStatement := rfl
example : type_of% R3.Krylov.typical = R3.Krylov.TypicalStatement := rfl
example : type_of% R3.Krylov.global_existence = R3.Krylov.ExistenceStatement := rfl
example : type_of% R3.Krylov.rank_one_witness = R3.Krylov.RankOneWitnessStatement := rfl

example : type_of% R3.TraceCoupling.mechanism = R3.TraceCoupling.MechanismStatement := rfl
example : type_of% R3.TraceCoupling.first_integral = R3.TraceCoupling.FirstIntegralStatement := rfl
example : type_of% R3.TraceCoupling.bounded_average = R3.TraceCoupling.BoundedAverageStatement := rfl
example : type_of% R3.TraceCoupling.global_existence = R3.TraceCoupling.ExistenceStatement := rfl
example : type_of% R3.TraceCoupling.witness = R3.TraceCoupling.WitnessStatement := rfl

example : type_of% R3.DoubleEntry.direction = R3.DoubleEntry.DirectionStatement := rfl
example : type_of% R3.DoubleEntry.obstruction = R3.DoubleEntry.ObstructionStatement := rfl
example : type_of% R3.DoubleEntry.natural_witness = R3.DoubleEntry.WitnessStatement := rfl

example : type_of% R3.DoubleTracking.tracking = R3.DoubleTracking.TrackingStatement := rfl
example : type_of% R3.DoubleTracking.witness = R3.DoubleTracking.WitnessStatement := rfl

#print axioms R3.local_estimate
#print axioms R3.boundary_tracking
#print axioms R3.central_coefficients
#print axioms R3.sliding_tracking
#print axioms R3.good_one
#print axioms R3.variable_slope
#print axioms R3.sliding_orbit
#print axioms R3.compact_phase
#print axioms R3.joint_example
#print axioms R3.bounded_noise_example

#print axioms R3.Extension.extension_geometry
#print axioms R3.Extension.extension_tracking
#print axioms R3.Extension.extension_adiabatic
#print axioms R3.Extension.firstSliding_raw
#print axioms R3.Extension.example_nontrivial
#print axioms R3.Extension.example_nonnegative

#print axioms R3.Action.scaling
#print axioms R3.Action.original_step
#print axioms R3.Action.normalized_jacobian
#print axioms R3.Action.chart
#print axioms R3.Action.circle_primitive_smooth
#print axioms R3.Action.differential_corrector
#print axioms R3.Action.universal_of_differential
#print axioms R3.Action.adiabatic_of_universalCorrector
#print axioms R3.Action.adiabatic
#print axioms R3.Action.conf_compact
#print axioms R3.Action.confinement_local
#print axioms R3.Action.confinement_drift
#print axioms R3.Action.cold_step
#print axioms R3.Action.cold_sequence
#print axioms R3.Action.area_coercive
#print axioms R3.Action.quartic_local
#print axioms R3.Action.quartic_drift
#print axioms R3.Action.quartic_separation
#print axioms R3.Action.slow_equations
#print axioms R3.Action.unit_seed_area_pos

#print axioms NoiseR3.trapping
#print axioms NoiseR3.block_separation
#print axioms NoiseR3.logarithmic_scale
#print axioms NoiseR3.gaussian_separation

#print axioms R3.Krylov.determinant_law
#print axioms R3.Krylov.energy_law
#print axioms R3.Krylov.conservation
#print axioms R3.Krylov.bounded_average
#print axioms R3.Krylov.typical
#print axioms R3.Krylov.global_existence
#print axioms R3.Krylov.rank_one_witness

#print axioms R3.TraceCoupling.mechanism
#print axioms R3.TraceCoupling.first_integral
#print axioms R3.TraceCoupling.bounded_average
#print axioms R3.TraceCoupling.global_existence
#print axioms R3.TraceCoupling.witness

#print axioms R3.DoubleEntry.direction
#print axioms R3.DoubleEntry.obstruction
#print axioms R3.DoubleEntry.natural_witness
#print axioms R3.DoubleEntry.stationary_data

#print axioms R3.DoubleTracking.tracking
#print axioms R3.DoubleTracking.witness

end EoS.Checks

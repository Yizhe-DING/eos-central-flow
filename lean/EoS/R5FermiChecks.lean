module
public import EoS.R5RobustFlat
public import EoS.R5RobustSharpStep
public import EoS.R5RobustParity
public import EoS.R5FlatCovariance
public import EoS.R5FermiIdentities
public import EoS.R5FermiGaugeLocal
public import EoS.R5FermiShape
public import EoS.R5FermiShapeChart
public import EoS.R5FermiPair
public import EoS.R5FermiAmbientMoment
public import EoS.R5ParabolicTilt

public section
noncomputable section
namespace EoS.Checks.R5
open EoS.R5

example : type_of% Robust.flat_of_core =
    (Robust.CoreStatement → Flat.TrackingBoundedStatement ∧ Flat.DriftStatement ∧
      Flat.CovarianceStatement) := rfl
example : type_of% Flat.Covariance.of_bounded_tracking =
    (Flat.TrackingBoundedStatement → Flat.CovarianceStatement) := rfl
example : type_of% GaugeTest.gaugeObstruction = GaugeTest.GaugeObstructionStatement := rfl
example : type_of% FermiGauge.Model.reduction_obstruction =
    FermiGauge.Model.ReductionObstructionStatement := rfl
example : type_of% FermiShape.shape = FermiShape.ShapeStatement := rfl
example : type_of% FermiGauge.Model.pair_obstruction = FermiGauge.Model.PairStatement := rfl
example : type_of% FermiAmbientMoment.ambient_moment = FermiAmbientMoment.AmbientMomentStatement := rfl
example : type_of% ParabolicTilt.parabolic_tilt_witness = ParabolicTilt.WitnessStatement := rfl

example : Robust.Admissible FermiGauge.Model.data (fun _ _ => 0) :=
  (Robust.ofFlat FermiGauge.Model.data).admissible

example : FermiShape.Gauge (fun _ => 1) (fun _ => 0) :=
  ⟨differentiableAt_const _, differentiableAt_const _, rfl, rfl,
    Filter.Eventually.of_forall (fun _ => by norm_num)⟩

#print axioms Robust.flat_of_core
#print axioms Robust.tangent_step
#print axioms Robust.sharp_increment
#print axioms Robust.Parity.signed_tangent
#print axioms Robust.Parity.paired_tangent
#print axioms Flat.Covariance.of_bounded_tracking
#print axioms Fermi.normal_line
#print axioms Fermi.normal_covector
#print axioms Fermi.morse_bott_linear_term
#print axioms Fermi.tangent_taylor
#print axioms Fermi.tangential_split
#print axioms Fermi.inverse_taylor
#print axioms Fermi.solve_inverse_blocks
#print axioms Fermi.tangent_chain_rule
#print axioms Fermi.connection_quadratic
#print axioms Fermi.connection_skew
#print axioms Fermi.no_uniform_pure_cubic
#print axioms FermiGauge.Model.physical_loss_pullback
#print axioms GaugeTest.gaugeObstruction
#print axioms GaugeTest.entranceFactor_of_admissible
#print axioms FermiGauge.Model.reduction_obstruction
#print axioms FermiGauge.Model.actual_not_admissible
#print axioms FermiGauge.Model.no_local_entrance_extension
#print axioms FermiShape.shape
#print axioms FermiShape.chart_shape
#print axioms FermiGauge.Model.pair_obstruction
#print axioms FermiAmbientMoment.ambient_moment
#print axioms ParabolicTilt.parabolic_tilt_witness
end EoS.Checks.R5

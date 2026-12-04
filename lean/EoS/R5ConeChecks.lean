module
public import EoS.R5ConeFlat
public import EoS.R5ConeInvariance
public import EoS.R5ConeCovariance
public import EoS.R5ConeSlavingOrbit
public import EoS.R5ConeCriticalPrefix
public import EoS.R5ConeCriticalTransient
public import EoS.R5ConeOrientedCoefficients
public import EoS.R5ConeCoupledCovariance
public import EoS.R5FermiConeObstruction
public import EoS.R5FermiSplitModel
public import EoS.R5FermiCoreTransfer

/-! R5-04 regression checks. These connect the two frozen cone predicates,
the entry estimate, and the original physical orbit to the proved interfaces. -/
public section
noncomputable section
namespace EoS.Checks.R5.Cone
open EoS.R5
open EoS.R5.Cone

example : ¬ ConeAdmissible FermiGauge.Model.data FermiGauge.Model.remainder :=
  FermiGauge.Model.actual_not_cone_admissible

example : SplitAdmissible FermiGauge.Model.data FermiGauge.Model.remainder :=
  FermiGauge.Model.actual_split_admissible

example (mode : FiberBound) :
    TrackingBoundedStatement (fun D => AdmissibleFor mode D.flat D.remainder) →
      InvarianceStatement (fun D => AdmissibleFor mode D.flat D.remainder) :=
  invariance_of_tracking mode

example (mode : FiberBound)
    (track : TrackingBoundedStatement (fun D => AdmissibleFor mode D.flat D.remainder))
    (drift : DriftStatement (fun D => AdmissibleFor mode D.flat D.remainder)) :
    CoreFor (fun D => AdmissibleFor mode D.flat D.remainder) :=
  ⟨track, drift, Covariance.of_bounded_tracking mode track⟩

example : SplitCoreStatement →
    Flat.TrackingBoundedStatement ∧ Flat.DriftStatement ∧ Flat.CovarianceStatement :=
  flat_of_core .split

example {m q d : ℕ} (hm : 1 ≤ m) (D : FermiCore.Data m q d)
    (adm : SplitAdmissible D.flat (FermiCore.remainder D)) :
    SplitCoreStatement → FermiCore.CoreOn D :=
  FermiCore.physical_of_core hm D adm

#print axioms FermiGauge.Model.actual_not_cone_admissible
#print axioms FermiGauge.Model.actual_split_admissible
#print axioms Slaving.actual_entry_layer
#print axioms Critical.critical_prefix
#print axioms Critical.signed_fields
#print axioms CriticalLog.physical_phase
#print axioms CoupledPolynomial.true_drift_tracking
#print axioms CoupledPolynomial.true_full_covariance
#print axioms invariance_of_tracking
#print axioms Covariance.of_bounded_tracking
#print axioms flat_of_core
#print axioms FermiCore.physical_of_core
end EoS.Checks.R5.Cone

module
public import EoS.R5ConeCore
public import EoS.R5ConeInvariance

/-! Check the unrestricted theorems against the frozen cone and flat interfaces,
including invariance on the entire slow-time interval. -/
public section
namespace EoS.Checks.R5.BoundedCone
open EoS.R5

example : Cone.SplitCoreStatement := Cone.split_core
example : Cone.CoreStatement := Cone.isotropic_core
example : Cone.InvarianceStatement (fun D => Cone.SplitAdmissible D.flat D.remainder) :=
  Cone.invariance_of_tracking .split Cone.split_core.1
example : Cone.InvarianceStatement (fun D => Cone.ConeAdmissible D.flat D.remainder) :=
  Cone.invariance_of_tracking .isotropic Cone.isotropic_core.1
example : Flat.TrackingBoundedStatement ∧ Flat.DriftStatement ∧ Flat.CovarianceStatement :=
  Flat.bounded_core

#print axioms Cone.split_core
#print axioms Cone.isotropic_core
#print axioms Flat.bounded_core
end EoS.Checks.R5.BoundedCone

module
public import EoS.R5ConeActualActionPair
public import EoS.R5ConeGlobalBootstrap
public import EoS.R5ConeClassInclusion
public import EoS.R5ConeFlat

/-! The bounded-depth position, drift and covariance theorems for the
split and isotropic cone classes, and their Euclidean zero-remainder case. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone

theorem split_core : SplitCoreStatement := by
  apply Confinement.core_of_local_pairs .split
  intro m q D adm S hs sub A B hA _
  exact ConeMetric.Fields.actual_action_pair D adm hs sub hA

theorem isotropic_core : CoreStatement := isotropic_core_of_split split_core

end EoS.R5.Cone
namespace EoS.R5.Flat

theorem bounded_core : TrackingBoundedStatement ∧ DriftStatement ∧ CovarianceStatement :=
  Cone.flat_of_core .split Cone.split_core

#print axioms EoS.R5.Cone.split_core
#print axioms EoS.R5.Cone.isotropic_core
#print axioms bounded_core
end EoS.R5.Flat

module

public import EoS.R5GlobalSeed
public import EoS.R5StableSeed
public import EoS.R5SharpDepth
public import EoS.R5AnisotropicModes

public import EoS.R5CurvedWitness

public import EoS.R5CycleObstruction

public import EoS.R5LifetimeObstruction

public import EoS.R5FlatWitness

public import EoS.R5FlatCovariance

public section
namespace EoS.Checks.R5
open EoS.R5

example : type_of% SeedObstruction.geometry = SeedObstruction.GeometryStatement := rfl
example : type_of% SeedObstruction.invariant_branch = SeedObstruction.BranchStatement := rfl
example : type_of% SeedObstruction.tracking_obstruction = SeedObstruction.TrackingObstruction := rfl
example : type_of% GlobalSeed.geometry = GlobalSeed.GeometryStatement := rfl
example : type_of% GlobalSeed.invariant_branch = GlobalSeed.BranchStatement := rfl
example : type_of% GlobalSeed.tracking_obstruction = GlobalSeed.TrackingObstruction := rfl

#print axioms SeedObstruction.geometry
#print axioms SeedObstruction.invariant_branch
#print axioms SeedObstruction.tracking_obstruction
#print axioms GlobalSeed.geometry
#print axioms GlobalSeed.invariant_branch
#print axioms GlobalSeed.tracking_obstruction

example : type_of% Anisotropic.balanced_pair = Anisotropic.BalancedPairStatement := rfl
example : type_of% Anisotropic.nonunique = Anisotropic.NonuniqueStatement := rfl
example : type_of% Anisotropic.mixed_witness = Anisotropic.WitnessStatement := rfl

#print axioms Anisotropic.balanced_pair
#print axioms Anisotropic.nonunique
#print axioms Anisotropic.mixed_witness

example : type_of% SharpDepth.geometry = SharpDepth.GeometryStatement := rfl
example : type_of% SharpDepth.identities = SharpDepth.IdentitiesStatement := rfl
example : type_of% SharpDepth.endpoint = SharpDepth.EndpointStatement := rfl

#print axioms SharpDepth.geometry
#print axioms SharpDepth.identities
#print axioms SharpDepth.endpoint

example : type_of% StableSeed.geometry = StableSeed.GeometryStatement := rfl
example : type_of% StableSeed.stable_orbit = StableSeed.OrbitStatement := rfl
example : type_of% StableSeed.tracking_obstruction = StableSeed.TrackingObstruction := rfl

#print axioms StableSeed.geometry
#print axioms StableSeed.stable_orbit
#print axioms StableSeed.tracking_obstruction

example : type_of% Flat.Witness.curved_witness = Flat.Witness.CurvedWitnessStatement := rfl

#print axioms Flat.Witness.curved_witness

example : type_of% CycleObstruction.geometry = CycleObstruction.GeometryStatement := rfl
example : type_of% CycleObstruction.no_cycle = CycleObstruction.NoCycleStatement := rfl

#print axioms CycleObstruction.geometry
#print axioms CycleObstruction.no_cycle

example : type_of% LifetimeObstruction.geometry = LifetimeObstruction.GeometryStatement := rfl
example : type_of% LifetimeObstruction.exact_cycle = LifetimeObstruction.ExactCycleStatement := rfl
example : type_of% LifetimeObstruction.finite_horizon = LifetimeObstruction.FiniteHorizonStatement := rfl

#print axioms LifetimeObstruction.geometry
#print axioms LifetimeObstruction.exact_cycle
#print axioms LifetimeObstruction.finite_horizon

example : type_of% Flat.Witness.flat_witness = Flat.Witness.FlatWitnessStatement := rfl

#print axioms Flat.Witness.flat_witness

example : type_of% Flat.Covariance.of_tracking = (Flat.TrackingStatement → Flat.CovarianceStatement) := rfl

#print axioms Flat.Covariance.of_tracking

end EoS.Checks.R5

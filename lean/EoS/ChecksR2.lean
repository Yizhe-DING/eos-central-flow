module

public import EoS.ClassAGlobalGeometry
public import EoS.TwoModeVariation
public import EoS.CoupledSeedLimit
public import EoS.SeedR2ActionDrift
public import EoS.SeedR2AllExcursion
public import EoS.SeedR2Recovery
public import EoS.SeedR2Shift
public import EoS.GenericR2Data
public import EoS.GenericR2Orbit
public import EoS.TwoModeGlobal
public import EoS.TwoModeR2

public section
namespace EoS.Checks

example : type_of% ClassA.boundary_tracking = ClassA.BoundaryStatement := rfl
example : type_of% Coupled.coupled_tracking = Coupled.CoupledStatement := rfl
example : type_of% ClassA.seed_excursion = ClassA.SeedExcursionStatement := rfl
example : type_of% ClassA.all_seed_excursion = ClassA.AllSeedExcursionStatement := rfl
example : type_of% Coupled.coupled_seed = Coupled.CoupledSeedStatement := rfl
example : type_of% ClassA.entry_action = ClassA.EntryActionStatement := rfl
example : type_of% ClassA.action_drift = ClassA.ActionDriftStatement := rfl
example : type_of% Seed.shifted_delay = Seed.ShiftedDelayStatement := rfl
example : type_of% Seed.sharp_recovery = Seed.SharpRecoveryStatement := rfl
example : type_of% TwoMode.axis_instability = TwoMode.AxisInstabilityStatement := rfl
example : type_of% TwoMode.generic_data = TwoMode.GenericDataStatement := rfl
example : type_of% TwoMode.generic_orbit = TwoMode.GenericOrbitStatement := rfl
example : type_of% TwoMode.global_existence = TwoMode.GlobalExistenceStatement := rfl

example : type_of% Realization.global_transfer = Realization.GlobalTransferStatement := rfl
example : type_of% TwoMode.axis_variation = TwoMode.AxisVariationStatement := rfl

#print axioms Realization.global_transfer
#print axioms Realization.seed_positions
#print axioms Realization.transfer_witness
#print axioms TwoMode.axis_variation
#print axioms Coupled.coupled_seed_limit
#print axioms ClassA.boundary_tracking
#print axioms Coupled.coupled_tracking
#print axioms ClassA.seed_excursion
#print axioms ClassA.all_seed_excursion
#print axioms Coupled.coupled_seed
#print axioms ClassA.entry_action
#print axioms ClassA.action_drift
#print axioms ClassA.relative_action_change
#print axioms Seed.shifted_delay
#print axioms Seed.sharp_recovery
#print axioms TwoMode.axis_instability
#print axioms TwoMode.generic_data
#print axioms TwoMode.generic_orbit
#print axioms TwoMode.global_existence

end EoS.Checks

module

public import EoS.Confinement
public import EoS.DelayGeometry
public import EoS.Diagnostics.ZeroMultiplier
public import EoS.InteriorPair
public import EoS.Recovery
public import EoS.Sliding
public import EoS.TwoMode

public section
namespace EoS.Checks

example : type_of% Confinement.permanent_confinement = Confinement.ConfinementStatement := rfl
example : type_of% Confinement.interior_pair_obstruction = Confinement.InteriorPairStatement := rfl
example : type_of% Delay.delay_lower_bound = Delay.DelayStatement := rfl
example : type_of% Delay.recovery_bounds = Delay.RecoveryStatement := rfl
example : type_of% Sliding.active_sliding = Sliding.SlidingStatement := rfl
example : type_of% TwoMode.two_mode_periodic = TwoMode.PeriodicStatement := rfl
example : type_of% TwoMode.two_mode_escape = TwoMode.EscapeStatement := rfl

#print axioms Confinement.permanent_confinement
#print axioms Confinement.interior_pair_obstruction
#print axioms Delay.delay_lower_bound
#print axioms Delay.recovery_bounds
#print axioms Sliding.active_sliding
#print axioms TwoMode.two_mode_periodic
#print axioms TwoMode.two_mode_escape

end EoS.Checks

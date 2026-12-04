module

public import EoS.R4ActionLift
public import EoS.R4ActionMoving

public section
namespace EoS.R4

theorem pair_action_jet : PairActionJet := pair_action_of_jets raw_pair_jets moving_corrector

example : type_of% pair_action_jet = PairActionJet := rfl
#print axioms pair_action_jet

end EoS.R4

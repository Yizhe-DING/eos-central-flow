module

public import EoS.R3ConfIteration
public import EoS.R3ConfinementCompact
public import EoS.R3ConfLocal

public section
namespace EoS.R3.Action

theorem confinement_drift : ConfinementDriftStatement :=
  confinement_from_local conf_compact confinement_local

end EoS.R3.Action

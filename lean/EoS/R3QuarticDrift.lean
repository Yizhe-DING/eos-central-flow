module

public import EoS.R3QuarticIteration
public import EoS.R3QuarticLocal
public import EoS.R3AreaCoercive

public section
namespace EoS.R3.Action

theorem quartic_drift : QuarticDriftStatement :=
  quartic_from_local area_coercive quartic_local

end EoS.R3.Action

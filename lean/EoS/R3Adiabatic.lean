module

public import EoS.R3Averaging
public import EoS.R3TaylorCorrector
public import EoS.R3AreaDifferential

@[expose] public section
noncomputable section
namespace EoS.R3.Action

/-- Fixed slow horizons and compact logarithmic seed sets in the moving
quadratic family. The periodic primitive is constructed at the centre too. -/
theorem adiabatic : AdiabaticStatement :=
  adiabatic_of_universalCorrector (universal_of_differential differential_corrector)

end EoS.R3.Action

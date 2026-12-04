module
public import EoS.R5FermiCore

/-! Type checks against both frozen physical conclusions, using the original
Cartesian gradient descent, its chart target, and its normal displacement. -/
public section
namespace EoS.Checks.R5.BoundedFermi
open EoS.R5

example : FermiCore.CoreStatement := FermiCore.general_core
example : FermiCore.FlatCoreStatement := FermiCore.isometric_core

#print axioms FermiCore.general_core
#print axioms FermiCore.isometric_core
end EoS.Checks.R5.BoundedFermi

module
public import EoS.R5ConeCore
public import EoS.R5FermiPatchCore

/-! Bounded-depth physical laws for original Euclidean gradient descent
with isometric valley coordinates and arbitrary orthonormal normal frames. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore

theorem isometric_core : FlatCoreStatement := flat_core_of_split Cone.split_core

#print axioms isometric_core
end EoS.R5.FermiCore

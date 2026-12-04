module
public import EoS.R5FermiIsometricCore

/-! Bounded-depth physical laws for original Euclidean gradient descent
with arbitrary orthonormal Fermi frames and the induced valley metric. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore

theorem general_core : CoreStatement := core_of_split Cone.split_core

#print axioms general_core
end EoS.R5.FermiCore

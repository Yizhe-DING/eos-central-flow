module
public import EoS.R5FermiSplitFactors
public import EoS.R5FermiRemainderGerm
public import EoS.R5FermiActualFactors
public import EoS.R5FermiCoreTransfer

/-! Goal: apply local factors to the actual Euclidean gradient step in an
adapted chart. Progress: assemble the geometric reduction. Next: verify. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Fermi.Weighted
variable {m q d : ℕ}

/-- The actual Fermi remainder satisfies every repaired cone bound in an
adapted Fermi chart of arbitrary dimension and induced metric. -/
theorem adapted_admissible (D : Data m q d) (h : Adapted D) :
    Cone.SplitAdmissible D.flat (remainder D) :=
  split_of_factors D.flat (axis q) h (fun p => remainder D p.2 p.1)
    (fun _ hy => remainder_smooth_zero D hy) (actual_factors D h)

/-- The geometric hypotheses of the physical transfer theorem follow from
the Fermi data in adapted coordinates. -/
theorem adapted_core_of_split (hm : 1≤m) (D : Data m q d) (h : Adapted D)
    (core : Cone.SplitCoreStatement) : CoreOn D :=
  physical_of_core (mode:=.split) hm D (adapted_admissible D h) core

#print axioms adapted_admissible
#print axioms adapted_core_of_split
end EoS.R5.FermiCore

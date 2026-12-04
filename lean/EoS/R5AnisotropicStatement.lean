module

public import EoS.TwoModeData

@[expose] public section
noncomputable section

namespace EoS.R5.Anisotropic

open EoS.TwoModeData (Normal Sym frob scale identity)

/-- Sym₂ coordinates are (11,12,22). All linear maps on this finite
dimensional space are continuous; symmetry below uses the Frobenius pairing. -/
abbrev Op := Sym →L[ℝ] Sym

def outer (v : Normal) : Sym := (v.1*v.1,v.1*v.2,v.2*v.2)

def action (A : Sym) (v : Normal) : Normal :=
  (A.1*v.1+A.2.1*v.2,A.2.1*v.1+A.2.2*v.2)

def posDef (A : Sym) : Prop := ∀ v : Normal, v ≠ 0 → 0 < frob A (outer v)

def Admissible (K : Op) (S : Sym) : Prop :=
  (∀ A B : Sym, frob A (K B) = frob (K A) B) ∧
  (∀ A : Sym, A ≠ 0 → 0 < frob A (K A)) ∧ posDef S ∧ posDef (K S)

/-- Actual two-critical-mode ODE at unit time scale, with constant drive (K S)/2. -/
def rate (K : Op) (S : Sym) (v : Normal) : Sym := scale (1/2) (K (S-outer v))

def Solves (K : Op) (S : Sym) (a : ℝ → Normal) (U : ℝ → Sym) : Prop :=
  ∀ t : ℝ, HasDerivAt a (action (U t) (a t)) t ∧ HasDerivAt U (rate K S (a t)) t

def average (a : ℝ → Normal) (T : ℝ) : Sym :=
  ((∫ t in (0:ℝ)..T, (a t).1*(a t).1)/T,
   (∫ t in (0:ℝ)..T, (a t).1*(a t).2)/T,
   (∫ t in (0:ℝ)..T, (a t).2*(a t).2)/T)

def balanced (K : Op) (S : Sym) (v : Normal) : Prop :=
  v ≠ 0 ∧ action (K (S-outer v)) v = 0

/-- This algebraic intermediate expresses the two distinct critical
projectors without making any periodicity or boundedness assumption. -/
def BalancedPairStatement : Prop := ∀ (K : Op) (S : Sym), Admissible K S →
  ∃ v w : Normal, balanced K S v ∧ balanced K S w ∧ outer v ≠ outer w

/-- Both solutions start at U=0. Nonzero linear slope specifies the escape
of U, while the actual finite-time Cesàro average already equals vvᵀ. -/
def Mode (K : Op) (S : Sym) (v : Normal) : Prop :=
  v ≠ 0 ∧ outer v ≠ S ∧ rate K S v ≠ 0 ∧
  let a := fun _ : ℝ => v
  let U := fun t : ℝ => scale t (rate K S v)
  U 0 = 0 ∧ Solves K S a U ∧ ∀ T : ℝ, 0 < T → average a T = outer v

def NonuniqueStatement : Prop := ∀ (K : Op) (S : Sym), Admissible K S →
  ∃ v w : Normal, Mode K S v ∧ Mode K S w ∧ outer v ≠ outer w

/-- Concrete nonisotropic coupling mixes the diagonal entries, has positive
target I and positive drive, and is outside the identity-plus-trace family. -/
def WitnessStatement : Prop := ∃ K : Op,
  (∀ A : Sym, K A = (2*A.1+A.2.2,A.2.1,A.1+3*A.2.2)) ∧
  Admissible K identity ∧ K identity = (3,0,4) ∧
  Mode K identity (Real.sqrt (3/2),0) ∧ Mode K identity (0,Real.sqrt (4/3))

end EoS.R5.Anisotropic

module

public import EoS.R4ActionVariable

/- Goal: derive the two-step action inputs from the signed oscillator update.
   Progress: calculate both component jets at zero including the slaved drive.
   Next: prove the Fermi and flat recursions approximate this oscillator. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeOscillator
open R3.Action R4.Action
open scoped ContDiff

abbrev Phase := ℝ × ℝ

def logSource (a lam c d : ℝ) (p : Phase) :=
  (lam-a^2)*p.2^2/2 + c*Real.exp (2*p.1) + d

def momentumSource (lam h : ℝ) (p : Phase) :=
  -(h+lam*Real.exp (2*p.1)/2)*p.2

/-- The order-two normal form after eliminating the quadratic term of the
    critical amplitude. A smooth odd coefficient may depend on both phases. -/
def step (a b lam h c d : ℝ) (odd : Phase → ℝ) (sign t : ℝ) (p : Phase) : Phase :=
  (p.1+t*(a*p.2)+t^2*logSource a lam c d p,
   p.2+t*(a*drive b p.1)+t^2*(momentumSource lam h p+sign*odd p))

def pair (a b lam h c d : ℝ) (odd : Phase → ℝ) (sign t : ℝ) (p : Phase) : Phase :=
  step a b lam h c d odd (-sign) t (step a b lam h c d odd sign t p)

/-- Pull back a single Euler increment at zero step size. The second Taylor
    coefficient needs only the value of the quadratic forcing there. -/
private theorem increment {x v e : ℝ → ℝ} {a b k : ℝ} (X : Jet2 x a b k)
    (sv : ContDiffAt ℝ ∞ v 0) (se : ContDiffAt ℝ ∞ e 0) {dv : ℝ}
    (V : HasDerivAt v dv 0) :
    Jet2 (fun t => x t+t*v t+t^2*e t) a (b+v 0) (k+2*dv+2*e 0) := by
  obtain ⟨_,Vj⟩ := Jet2.of_smooth sv V
  obtain ⟨_,Ej⟩ := Jet2.of_smooth se ((se.differentiableAt (by simp)).hasDerivAt)
  have j := (X.add (Jet2.time.mul Vj)).add (Jet2.time.sq.mul Ej)
  convert j using 1 <;> first | rfl | ring

/-- The two raw logarithmic and momentum jets are independent of the odd
    forcing at arbitrary phase and either initial sign. -/
theorem pair_jets (a b lam h c d sign : ℝ) (odd : Phase → ℝ) (sm : ContDiff ℝ ∞ odd)
    (l u : ℝ) :
    let P (t : ℝ) := pair a b lam h c d odd sign t (l,u)
    let Q := Real.exp (2*l)
    let f := drive b l
    Jet2 (fun t => (P t).1) l (2*a*u) (2*(a^2*f+(lam-a^2)*u^2+2*c*Q+2*d)) ∧
    Jet2 (fun t => (P t).2) u (2*a*f) (2*(-(2*h+(lam+a^2)*Q)*u)) := by
  intro P Q f
  let p : Phase := (l,u)
  let S (t : ℝ) := step a b lam h c d odd sign t p
  have S₀ : S 0 = p := by simp [S,step]
  have L := increment (Jet2.const l) contDiffAt_const contDiffAt_const
    (e:=fun _ => logSource a lam c d p) (hasDerivAt_const (0:ℝ) (a*u))
  have U := increment (Jet2.const u) contDiffAt_const contDiffAt_const
    (e:=fun _ => momentumSource lam h p+sign*odd p) (hasDerivAt_const (0:ℝ) (a*f))
  change Jet2 (fun t => (S t).1) _ _ _ at L
  change Jet2 (fun t => (S t).2) _ _ _ at U
  have smS : ContDiff ℝ ∞ S := by dsimp [S,step]; fun_prop
  have smooth1 : ContDiff ℝ ∞ (fun t => a*(S t).2) := by fun_prop
  have smooth2 : ContDiff ℝ ∞ (fun t => a*drive b (S t).1) := by unfold drive; fun_prop
  have el : ContDiff ℝ ∞ (fun t => logSource a lam c d (S t)) := by unfold logSource; fun_prop
  have eu : ContDiff ℝ ∞ (fun t => momentumSource lam h (S t)+(-sign)*odd (S t)) := by
    unfold momentumSource; fun_prop
  have f' := (hasDerivAt_const (0:ℝ) b).sub ((L.first.const_mul 2).exp.div_const 2)
  have lj := increment L smooth1.contDiffAt el.contDiffAt (U.first.const_mul a)
  have uj := increment U smooth2.contDiffAt eu.contDiffAt (f'.const_mul a)
  constructor
  · convert lj using 1 <;> first | rfl | simp [S₀,p,f,logSource,Q]; ring
  · convert uj using 1 <;> first | rfl | simp [S₀,p,f,momentumSource,Q]; ring

#print axioms pair_jets
end EoS.R5.ConeOscillator

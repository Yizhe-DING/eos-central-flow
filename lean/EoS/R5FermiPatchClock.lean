module
public import EoS.R5FermiGainShift
public import EoS.R5ConeRateIntegral
public import EoS.R5FermiCoreOrbit

/-! R5-04. Target: deterministic mesh entrances and exact gain concatenation
along a compact reference arc. Progress: control the mismatch between the
fixed slow-time entrance and its next physical GD step. Next: use the bounds
in the finite patch induction. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.Patch
open Flat (Vec Pt)
open Filter Set
open scoped ContDiff Topology InnerProductSpace
variable {m q d : ℕ}

def gain (D : Data m q d) (Y : ℝ → Vec m) (a b : ℝ) :=
  Real.exp (∫ x in a..b, Cone.kappa (asCone D) (Y x))

theorem rate_continuous (D : Data m q d) {Y : ℝ → Vec m} {T : ℝ} (flow : Cone.Flow (asCone D) T Y) :
    ContinuousOn (fun t => Cone.kappa (asCone D) (Y t)) (Icc 0 T) := by
  obtain ⟨K,hK,sub,r,hr,tube⟩ := Cone.Confinement.regular_tube _ flow
  obtain ⟨L,_,_,lip,_⟩ := Cone.Confinement.rate_bounds _ hK sub
  have yc : ContinuousOn Y (Icc 0 T) := fun t ht => (flow t ht).2.2.2.2.continuousWithinAt
  exact lip.continuousOn.comp yc (fun t ht => tube t ht _ (by simpa using hr.le))

theorem shifted_flow (D : Data m q d) {Y : ℝ → Vec m} {T u v : ℝ} (flow : Cone.Flow (asCone D) T Y)
    (hu : 0≤u) (hv : v≤T) :
    Cone.Flow (asCone D) (v-u) (fun s => Y (u+s)) := by
  have maps : MapsTo (fun s => u+s) (Icc 0 (v-u)) (Icc 0 T) := by
    intro s hs
    exact ⟨add_nonneg hu hs.1,by linarith [hs.2]⟩
  intro t ht
  obtain ⟨hy,hs,sa,b,der⟩ := flow (u+t) (maps ht)
  refine ⟨hy,hs,sa,b,?_⟩
  have d : HasDerivAt (fun s : ℝ => u+s) 1 t := (hasDerivAt_id t).const_add u
  simpa only [one_smul,Function.comp_def] using der.scomp t d.hasDerivWithinAt maps

theorem shifted_gain (D : Data m q d) (Y : ℝ → Vec m) (u s : ℝ) :
    gain D (fun t => Y (u+t)) 0 s = gain D Y u (u+s) := by
  unfold gain
  congr 1
  simpa only [add_zero] using intervalIntegral.integral_comp_add_left
    (a:=0) (b:=s) (fun x => Cone.kappa (asCone D) (Y x)) u

theorem split_gain (D : Data m q d) {Y : ℝ → Vec m} {T : ℝ} (flow : Cone.Flow (asCone D) T Y)
    {s t : ℝ} (hs : s∈Icc 0 T) (ht : t∈Icc 0 T) : gain D Y 0 t = gain D Y 0 s * gain D Y s t := by
  have cont := rate_continuous D flow
  have zero : (0:ℝ)∈Icc 0 T := ⟨le_rfl,hs.1.trans hs.2⟩
  have R {a b : ℝ} (ha : a∈Icc 0 T) (hb : b∈Icc 0 T) := (cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable (μ:=MeasureTheory.volume)
  unfold gain
  rw [←Real.exp_add,intervalIntegral.integral_add_adjacent_intervals (R zero hs) (R hs ht)]

theorem ceil_time {u ε : ℝ} (hu : 0≤u) (he : 0<ε) :
    u ≤ (⌈u/ε⌉₊ : ℝ)*ε ∧ (⌈u/ε⌉₊ : ℝ)*ε < u+ε := by
  have lo := (div_le_iff₀ he).mp (Nat.le_ceil (u/ε))
  have hi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hu he.le)) he
  rw [add_mul,div_mul_cancel₀ _ he.ne',one_mul] at hi
  exact ⟨lo,hi⟩

/-- Scalar error paid on crossing one patch. The gain computed in the local
reference clock and the true gain differ by at most d*δ. -/
theorem join_drift {I b a x g h h' C J U H d δ : ℝ}
    (hH : 0≤H) (hU : 0≤U) (ho : |b-I*g|≤C*δ) (hn : |a-b*h|≤J*δ)
    (seed : |I|≤U) (bg : |g|≤H) (bh : |h|≤H) (diff : |h-h'|≤d*δ) (target : x=g*h') :
    |a-I*x| ≤ (J+C*H+U*H*d)*δ := by
  have split : a-I*x = ((a-b*h)+(b-I*g)*h)+I*g*(h-h') := by rw [target]; ring
  rw [split]
  have first := (abs_add_le (a-b*h) ((b-I*g)*h)).trans (add_le_add hn
    ((abs_mul _ _).le.trans (mul_le_mul ho bh (abs_nonneg _) ((abs_nonneg _).trans ho))))
  have second : |I*g*(h-h')| ≤ U*H*(d*δ) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul seed bg (abs_nonneg _) hU) diff (abs_nonneg _) (mul_nonneg hU hH)
  exact (abs_add_le ..).trans ((add_le_add first second).trans_eq (by ring))

#print axioms rate_continuous
#print axioms split_gain
#print axioms ceil_time
#print axioms join_drift
end EoS.R5.FermiCore.Patch

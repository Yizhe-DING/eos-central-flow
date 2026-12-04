module
public import EoS.R5FermiTiltRescale

/-! R5-04. Target: apply the frozen area to enlarged entrance units exactly.
Progress: compare the two untranslated logarithmic potentials by shifting
the log-coordinate. Next: use the equality for a chart restart and its rate. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.Rescale
open Flat (Vec Pt)
open R3.Action Filter Set
open scoped ContDiff Topology InnerProductSpace
variable {m q d : ℕ}

theorem area_units {b d c : ℝ} (hb : 0<b) (hd : 0<d) (hc : 0<c) (ℓ p : ℝ) :
    area (b/c^2) d ((p/c)^2/2 + V (b/c^2) d (ℓ-Real.log c)) =
      area b d (p^2/2 + V b d ℓ) / c := by
  have bpos : 0 < b/c^2 := by positivity
  have centerE : R3.Action.center (b/c^2) d = R3.Action.center b d - Real.log c := by
    unfold R3.Action.center
    rw [show 2*(b/c^2)/d=(2*b/d)/c^2 by ring,Real.log_div (by positivity) (by positivity),Real.log_pow]
    ring
  have expE : Real.exp (2*(ℓ-Real.log c)) = Real.exp (2*ℓ)/c^2 := by
    rw [mul_sub, Real.exp_sub, two_mul (Real.log c), Real.exp_add,Real.exp_log hc,pow_two]
  have pot : V (b/c^2) d (ℓ-Real.log c) = (V b d ℓ + b*Real.log c)/c^2 := by
    unfold V
    rw [expE]
    ring
  rw [(scaling _ _ bpos hd).2.2,(scaling _ _ hb hd).2.2,centerE,pot,Real.sqrt_div hb.le,Real.sqrt_sq hc.le]
  have ratio : ((p/c)^2/2+(V b d ℓ+b*Real.log c)/c^2)/(b/c^2)+(R3.Action.center b d-Real.log c) =
      (p^2/2+V b d ℓ)/b+R3.Action.center b d := by
    field_simp [hc.ne',hb.ne']
    ring
  rw [ratio]
  ring

theorem physical_area_units (D : Data m q d) {c ε : ℝ} (hc : 0<c) (he : 0<ε) (p : Pt m q)
    (hb : 0<Robust.b (reference D) p.1) (hs : 0<Robust.slope (reference D) p.1)
    (hp : 0<Flat.amplitude D.flat ε p) :
    Cone.action (asCone (physical D (1/c^2))) (c^2*ε) p = Cone.action (asCone D) ε p / c := by
  let a := 1/c^2
  have ae : a*(c^2*ε)=ε := by dsimp [a]; field_simp
  have root : Real.sqrt (c^2*ε) = c*Real.sqrt ε := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc.le]
  have amp : Flat.amplitude (physical D a).flat (c^2*ε) p = Flat.amplitude D.flat ε p := by
    rw [amplitude,ae]
  let b := Robust.b (reference D) p.1
  let d₀ := (Robust.slope (reference D) p.1)^2
  let u := (D.flat.s p.1-2)/Real.sqrt ε
  let ℓ := Real.log (Flat.amplitude D.flat ε p/Real.sqrt ε)
  have bd : Robust.b (reference (physical D a)) p.1 = b/c^2 := by rw [drive]; dsimp [a,b]; ring
  have η := area_units (c:=c) hb (show 0<d₀ by dsimp [d₀]; positivity) hc ℓ u
  change area (Robust.b (reference (physical D a)) p.1) d₀
    (((D.flat.s p.1-2)/Real.sqrt (c^2*ε))^2/2 +
      V (Robust.b (reference (physical D a)) p.1) d₀
        (Real.log (Flat.amplitude (physical D a).flat (c^2*ε) p/Real.sqrt (c^2*ε)))) =
    area b d₀ (u^2/2 + V b d₀ ℓ) / c
  rw [bd,root,amp]
  have shift : Real.log (Flat.amplitude D.flat ε p/(c*Real.sqrt ε)) = ℓ-Real.log c := by
    rw [show Flat.amplitude D.flat ε p/(c*Real.sqrt ε)=(Flat.amplitude D.flat ε p/Real.sqrt ε)/c by ring]
    exact Real.log_div (by positivity) hc.ne'
  rw [shift,show (D.flat.s p.1-2)/(c*Real.sqrt ε)=u/c by dsimp [u]; ring]
  exact η

/-- A compact log-amplitude can always be registered as an entrance for
the same physical orbit at the enlarged tilt unit. -/
theorem enter_units (D : Data m q d) {c ε low : ℝ} (hc : 1≤c) (he : 0<ε)
    (hl : 0<low) (p : Pt m q) (y : Vec m) (B : ℝ) (hB : 0≤B)
    (hy : p.1 ∈ D.flat.openSet) (base : ‖p.1-y‖≤B*Real.sqrt ε)
    (stable : ‖Flat.perp D.flat p.1 p.2‖≤B*ε)
    (bounds : low*Real.sqrt ε ≤ Flat.amplitude D.flat ε p ∧ Flat.amplitude D.flat ε p≤c*Real.sqrt ε) :
    ∃ E, 0≤E ∧ E≤Real.log (c/low) ∧ Flat.Entry (physical D (1/c^2)).flat B (c^2*ε) E y p := by
  have cp : 0<c := by linarith
  have sp := Real.sqrt_pos.mpr he
  let x := Flat.amplitude D.flat ε p
  have xp : 0<x := lt_of_lt_of_le (mul_pos hl sp) bounds.1
  let z := c*Real.sqrt ε/x
  have z1 : 1≤z := (le_div_iff₀ xp).mpr (by simpa [x] using bounds.2)
  have zmax : z≤c/low := by
    apply (div_le_div_iff₀ xp hl).mpr
    have := mul_le_mul_of_nonneg_left bounds.1 cp.le
    dsimp [x]
    linarith only [this]
  have root := Real.sqrt_mul (sq_nonneg c) ε
  rw [Real.sqrt_sq cp.le] at root
  have trans : (1/c^2)*(c^2*ε)=ε := by field_simp
  refine ⟨Real.log z,Real.log_nonneg z1,Real.log_le_log (by linarith) zmax,hy,?_,?_,?_⟩
  · rw [root]
    exact base.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left sp.le hc) hB)
  · change ‖Flat.perp D.flat p.1 p.2‖ ≤ _
    exact stable.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left he.le (by nlinarith [sq_nonneg (c-1)])) hB)
  · rw [amplitude,trans,root,Real.exp_neg,Real.exp_log (lt_of_lt_of_le zero_lt_one z1)]
    change x=c*Real.sqrt ε*z⁻¹
    dsimp [z]
    field_simp

#print axioms area_units
#print axioms physical_area_units
#print axioms enter_units
end EoS.R5.FermiCore.Rescale

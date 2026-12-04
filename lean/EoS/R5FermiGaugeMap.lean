module

public import EoS.R5FermiGaugeData
public import EoS.R5FermiGaugeGeometry
public import EoS.R5FermiGaugeStatement

/-! Transform the complete Cartesian gradient descent step via its actual
inverse chart. Check the forced tangent component on the balanced entrances. -/

@[expose] public section
noncomputable section

namespace EoS.R5.FermiGauge.Model
open EoS.R5.Flat (Pt)
open EoS.R5.Flat.Witness (vec2)

abbrev Physical := (ℝ × ℝ) × (ℝ × ℝ)

/-- The valley is (u,y,0,0), and its rotating orthonormal normal frame is
exactly the pair of normal eigenvectors of the Cartesian loss. -/
def encode (p : Pt 2 1) : Physical :=
  ((p.1 0,p.1 1),(toX (p.1 1) (p.2 0) (p.2 1), toW (p.1 1) (p.2 0) (p.2 1)))

def decode (z : Physical) : Pt 2 1 :=
  (vec2 z.1.1 z.1.2, vec2 (normalX z.1.2 z.2.1 z.2.2) (normalW z.1.2 z.2.1 z.2.2))

theorem decode_encode (p : Pt 2 1) : decode (encode p) = p := by
  apply Prod.ext
  · ext i
    fin_cases i <;> rfl
  · ext i
    fin_cases i
    · exact (chart_inverse _ _ _).1
    · exact (chart_inverse _ _ _).2

theorem encode_decode (z : Physical) : encode (decode z) = z := by
  apply Prod.ext
  · rfl
  · exact Prod.ext (inverse_chart _ _ _).1 (inverse_chart _ _ _).2

theorem physical_loss_pullback (ε : ℝ) (p : Pt 2 1) :
    let z := encode p
    ambient ε z.1.1 z.1.2 z.2.1 z.2.2 = Flat.loss data ε p := by
  change ambient ε (p.1 0) (p.1 1) (toX _ _ _) (toW _ _ _) = _
  rw [pullback_identity]
  rfl

/-- All four partial derivatives in gd are taken in physical Cartesian
coordinates. Both the base point and the normal fiber are decoded afresh. -/
def step (ε : ℝ) (p : Pt 2 1) : Pt 2 1 :=
  let z := encode p
  decode (FermiGauge.gd ε z.1.1 z.1.2 z.2.1 z.2.2)

def remainder (ε : ℝ) (p : Pt 2 1) := step ε p - Flat.gd data ε p

theorem step_decomposition (ε : ℝ) (p : Pt 2 1) :
    Flat.gd data ε p + remainder ε p = step ε p := by
  unfold remainder
  abel

theorem encoded_step (ε : ℝ) (p : Pt 2 1) :
    let z := encode p
    encode (step ε p) = FermiGauge.gd ε z.1.1 z.1.2 z.2.1 z.2.2 := by
  exact encode_decode _

theorem remainder_y (t w : ℝ) : ((remainder (t^2) (seed t w)).1) 1 = -t*w := by
  change ((step (t^2) (seed t w)).1) 1 - ((Flat.gd data (t^2) (seed t w)).1) 1 = _
  rw [chart_y_step]
  change actualY (t^2) 0 0 (toX 0 t w) (toW 0 t w) - (0+t^2) = _
  simp [toX, toW, actual_y_zero]

theorem remainder_y_discrepancy (t w : ℝ) :
    ((remainder (t^2) (seed t w)).1) 1 = GaugeTest.discrepancy t w := by
  have heq : GaugeTest.slice (t^2) t w = fun y => ambient (t^2) 0 y t w := by
    funext y
    unfold GaugeTest.slice ambient normalX normalW FermiGauge.sharp
    ring
  unfold GaugeTest.discrepancy
  rw [heq, remainder_y]
  have ha := actual_y_zero (t^2) t w
  unfold actualY at ha
  linarith

end EoS.R5.FermiGauge.Model

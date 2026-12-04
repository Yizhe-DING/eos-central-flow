module

public import EoS.Prelude

@[expose] public section

noncomputable section
namespace EoS.Confinement

def s (y : ℝ) : ℝ := 2 + y + y^2
def g (x y : ℝ) : ℝ := s y / 2 * x^2
def h (y : ℝ) : ℝ := -s y
def loss (ε x y : ℝ) : ℝ := g x y + ε * h y

/-- Fixed-step Euclidean gradient descent in the two Cartesian coordinates, η = 1. -/
def step (ε : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 - deriv (fun u => loss ε u z.2) z.1,
   z.2 - deriv (fun v => loss ε z.1 v) z.2)

def orbit (ε : ℝ) (z₀ : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => z₀
  | k + 1 => step ε (orbit ε z₀ k)

/-- The only permanently confined orbits are the exact sign-alternating pair.
    Eventual confinement allows an arbitrary finite transient before entry. -/
def ConfinementStatement : Prop :=
  ∀ (ε : ℝ) (z₀ : ℝ × ℝ), 0 < ε → ε < 1 / 2 → z₀.1 ≠ 0 →
    ((∃ N : ℕ, ∀ k ≥ N, |(orbit ε z₀ k).2| ≤ 1 / 4) ↔
      z₀.1 ^ 2 = 2 * ε ∧ z₀.2 = 0)

end EoS.Confinement

namespace EoS.TwoMode

/-- The five independent components of a' = U a, U' = 2 I − a aᵀ,
    with U symmetric. Time and all coordinates are real. -/
def Solves (a b u v w : ℝ → ℝ) : Prop := ∀ t : ℝ,
  HasDerivAt a (u t * a t + v t * b t) t ∧
  HasDerivAt b (v t * a t + w t * b t) t ∧
  HasDerivAt u (2 - (a t)^2) t ∧
  HasDerivAt v (-(a t * b t)) t ∧
  HasDerivAt w (2 - (b t)^2) t

/-- A joint periodic solution that visits both coordinate axes. -/
def PeriodicStatement : Prop := ∃ a b u v w : ℝ → ℝ,
  Solves a b u v w ∧ 0 < 2 * Real.pi ∧
  Function.Periodic a (2 * Real.pi) ∧ Function.Periodic b (2 * Real.pi) ∧
  Function.Periodic u (2 * Real.pi) ∧ Function.Periodic v (2 * Real.pi) ∧
  Function.Periodic w (2 * Real.pi) ∧
  a 0 = 2 ∧ b 0 = 0 ∧ a (Real.pi / 2) = 0 ∧ b (Real.pi / 2) = 2

/-- For the same coefficients, a nonzero solution escapes and its second
    covariance entry averages to zero on every interval [0,T]. -/
def EscapeStatement : Prop := ∃ a b u v w : ℝ → ℝ,
  Solves a b u v w ∧ (∀ t, 0 < a t) ∧ (∀ t, b t = 0) ∧
  (∀ t, w t = 2 * t) ∧ Filter.Tendsto w Filter.atTop Filter.atTop ∧
  ∀ T : ℝ, 0 < T → (1 / T) * (∫ t in (0 : ℝ)..T, (b t)^2) = 0

end EoS.TwoMode

namespace EoS.Delay

/-- A four-dimensional polynomial valley with one uniformly stable transverse
    mode and a tangential direction. Coordinates are (x,r,y,w). -/
structure Point where
  x : ℝ
  r : ℝ
  y : ℝ
  w : ℝ

def s (y : ℝ) : ℝ := 2 + y + y^2

def loss (ε x r y w : ℝ) : ℝ := (s y * x^2 + r^2) / 2 - ε * (y+w)

def step (ε : ℝ) (p : Point) : Point :=
  ⟨p.x - deriv (fun u => loss ε u p.r p.y p.w) p.x,
   p.r - deriv (fun u => loss ε p.x u p.y p.w) p.r,
   p.y - deriv (fun u => loss ε p.x p.r u p.w) p.y,
   p.w - deriv (fun u => loss ε p.x p.r p.y u) p.w⟩

def εN (N : ℕ) : ℝ := 1 / (64 * (N : ℝ))

def orbit (N : ℕ) : ℕ → Point
  | 0 => ⟨Real.sqrt (εN N) / 8, 0, -(1 / 4), 0⟩
  | k+1 => step (εN N) (orbit N k)

/-- The projected solution starting from (-1/4,0) slides after t=1/4. -/
def projectedY (t : ℝ) : ℝ := min (t - 1 / 4) 0

/-- A positive slow-time interval of separation, from a nonzero critical
    component of order √ε and a strictly subcritical entry. -/
def DelayStatement : Prop := ∀ N : ℕ, 0 < N →
  (∀ k : ℕ, (orbit N k).x ≠ 0) ∧
  ∀ k : ℕ, 17*N ≤ k → k ≤ 18*N →
    1 / 128 ≤ (orbit N k).y - projectedY ((k : ℝ) * εN N) ∧
    (orbit N k).w = (k : ℝ) * εN N

end EoS.Delay

namespace EoS.Delay

/-- The same polynomial GD as above, initialized exactly at the sharpness threshold. -/
def thresholdOrbit (ε x₀ : ℝ) : ℕ → Point
  | 0 => ⟨x₀,0,0,0⟩
  | k+1 => step ε (thresholdOrbit ε x₀ k)

/-- Delay to the first recovery of half the natural amplitude scale. -/
def RecoveryStatement : Prop := ∀ (ε x₀ : ℝ), 0 < ε → x₀ ≠ 0 →
  let L := Real.log ((Real.sqrt ε/2) / |x₀|)
  1 ≤ L → ε*L ≤ 1/1024 → ∃ K : ℕ,
    (∀ j < K, |(thresholdOrbit ε x₀ j).x| < Real.sqrt ε/2) ∧
    Real.sqrt ε/2 ≤ |(thresholdOrbit ε x₀ K).x| ∧
    Real.sqrt (L/ε) ≤ (K:ℝ) ∧ (K:ℝ) ≤ 5*Real.sqrt (L/ε) ∧
    (1/2)*Real.sqrt (ε*L) ≤ (thresholdOrbit ε x₀ K).y ∧
    (thresholdOrbit ε x₀ K).y ≤ 5*Real.sqrt (ε*L) ∧
    (1/2)*Real.sqrt (ε*L) ≤ s (thresholdOrbit ε x₀ K).y-2 ∧
    s (thresholdOrbit ε x₀ K).y-2 ≤ 7*Real.sqrt (ε*L)

end EoS.Delay

namespace EoS.Sliding

/-- One normal coordinate x and two valley coordinates r,z. -/
structure Point where
  x : ℝ
  r : ℝ
  z : ℝ

def s (r : ℝ) : ℝ := 2+r+r^2

def loss (ε x r z : ℝ) : ℝ := s r*x^2/2 + ε*(-z-(1+z)*r)

def step (ε : ℝ) (p : Point) : Point :=
  ⟨p.x-deriv (fun u => loss ε u p.r p.z) p.x,
   p.r-deriv (fun u => loss ε p.x u p.z) p.r,
   p.z-deriv (fun u => loss ε p.x p.r u) p.z⟩

def orbit (ε x₀ : ℝ) : ℕ → Point
  | 0 => ⟨x₀,0,0⟩
  | k+1 => step ε (orbit ε x₀ k)

def q (ε x₀ : ℝ) (k : ℕ) := (orbit ε x₀ k).x^2/ε

/-- Active sliding with a time-dependent multiplier, proved from raw GD
    initial conditions for a fixed positive slow-time horizon. -/
def SlidingStatement : Prop := ∀ (ε x₀ : ℝ), 0 < ε → Real.sqrt ε ≤ 1/16 →
  1 ≤ x₀^2/ε → x₀^2/ε ≤ 3 →
  (∀ k : ℕ, (k:ℝ)*ε ≤ 1/1000 →
    |(orbit ε x₀ k).r| ≤ 3*Real.sqrt ε ∧
    |(orbit ε x₀ k).z-(k:ℝ)*ε| ≤ (3/1000)*Real.sqrt ε ∧ q ε x₀ k ≤ 24) ∧
  ∀ k L : ℕ, 0 < L → ((k:ℝ)+(L:ℝ))*ε ≤ 1/1000 →
    |(∑ j ∈ Finset.range L, q ε x₀ (k+j))/(L:ℝ) - 2*(1+(k:ℝ)*ε)| ≤
      150*Real.sqrt ε + 12/((L:ℝ)*Real.sqrt ε) + 4*(L:ℝ)*ε

end EoS.Sliding

namespace EoS.Confinement

def pairScale (N : ℕ) : ℝ := 1/(120000*(N:ℝ))
def pairOrbit (N : ℕ) := orbit ((pairScale N)^2) (2*Real.sqrt (2*(pairScale N)^2),0)

/-- Even after a fixed positive slow time, every block of slow length 8δ
    contains a failing adjacent pair. The full early slow-time tube is included. -/
def InteriorPairStatement : Prop := ∀ N : ℕ, 16 ≤ N →
  (∀ k : ℕ, k ≤ 240000*N^2 + 8*(120000*N) + 1 →
    |(pairOrbit N k).2| ≤ 2*pairScale N) ∧
  ∀ b : ℕ, b ≤ 240000*N^2 → ∃ k : ℕ, b ≤ k ∧ k ≤ b+8*(120000*N) ∧
    1/4 ≤ |((pairOrbit N k).1^2 + (pairOrbit N (k+1)).1^2)/(2*(pairScale N)^2)-2|

end EoS.Confinement

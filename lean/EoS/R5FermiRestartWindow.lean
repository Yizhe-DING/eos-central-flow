module
public import EoS.R5FermiRestartAction
public import EoS.R5FermiRestartClock
public import EoS.R5FermiAdaptedAdmissible

/-! R5-04. Target: restart the actual footpoint covariance on a compact
physical phase box. Progress: scale the frozen window and its normalization
by the same tilt factor. Next: use the overlap for short physical windows. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.Rescale
open Flat (Vec Pt)
open Filter Set
open scoped ContDiff Topology InnerProductSpace
variable {m q d : ℕ}

def moment (D : Data m q d) (ε : ℝ) (p : Pt m q) (k L : ℕ) (u w : Vec d) :=
  ∑ j ∈ Finset.range L,
    let n := displacement D (orbit D ε p (k+j))
    inner ℝ u n * inner ℝ w n

def target (D : Data m q d) (y : Vec m) (u w : Vec d) :=
  let v := D.frame y (D.flat.v y)
  Cone.sigma2 (asCone D) y * inner ℝ u v * inner ℝ w v

theorem restart_window (hm : 1≤m) (D : Data m q d) (ad : Adapted D) (core : Cone.SplitCoreStatement)
    {T : ℝ} {Y : ℝ → Vec m} (hT : 0≤T) (flow : Cone.Flow (asCone D) T Y)
    {B c low : ℝ} (hB : 0≤B) (hc : 1≤c) (hl : 0<low) (hlc : low≤c) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ ε p, 0<ε → ε≤μ → p∈D.chart.source →
      ‖p.1-Y 0‖≤B*Real.sqrt ε → ‖Flat.perp D.flat p.1 p.2‖≤B*ε →
      low*Real.sqrt ε ≤ Flat.amplitude D.flat ε p → Flat.amplitude D.flat ε p ≤ c*Real.sqrt ε →
      ∀ k L : ℕ, 0<L → ((k+L:ℕ):ℝ)*ε≤T → ∀ u w : Vec d, ‖u‖≤1 → ‖w‖≤1 →
      |moment D ε p k L u w / (L*ε) - target D (Y (k*ε)) u w| ≤
        C*(Real.sqrt ε + 1/(L*Real.sqrt ε) + L*ε) := by
  let a := 1/c^2
  let S := physical D a
  let Z (t : ℝ) := Y (a*t)
  have cp : 0<c := by linarith
  have ap : 0<a := by dsimp [a]; positivity
  have ca : a*c^2=1 := by dsimp [a]; field_simp
  have clock (t : ℝ) : a*(c^2*t)=t := by rw [←mul_assoc,ca,one_mul]
  have F : Cone.Flow (asCone S) (c^2*T) Z := by
    simpa [Z,zero_add] using flow_segment D (a:=a) (u:=0) (h:=c^2*T) flow ap le_rfl (by rw [clock,zero_add])
  let M := Real.log (c/low)
  obtain ⟨H,μ,hH,hμ,laws⟩ := adapted_core_of_split hm S ad core (c^2*T) Z
    (mul_nonneg (sq_nonneg c) hT) F B M hB (Real.log_nonneg ((one_le_div hl).mpr hlc))
  refine ⟨H*c^4,μ/c^2,by positivity,by positivity,?_⟩
  intro ε p he hsmall src yb st lo up k L hL endT u w hu hw
  let e := c^2*ε
  have ep : 0<e := mul_pos (sq_pos_of_pos cp) he
  have ae : a*e=ε := clock ε
  have δp := Real.sqrt_pos.mpr he
  have sqrtE : Real.sqrt e = c*Real.sqrt ε := by unfold e; rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq cp.le]
  have mem : p.1∈D.flat.openSet := (D.source_eq ▸ src).1
  obtain ⟨E,E0,EM,entry⟩ := enter_units D hc he hl p (Y 0) B hB mem yb st ⟨lo,up⟩
  have start : Z 0 = Y 0 := by simp [Z]
  rw [← start] at entry
  have law := (laws e E p ep (by simpa [e,mul_comm] using (le_div_iff₀ (sq_pos_of_pos cp)).mp hsmall)
    E0 EM src entry).2 k L hL (by dsimp [e]; nlinarith only [mul_le_mul_of_nonneg_left endT (sq_nonneg c)]) u w hu hw
  change |moment S e p k L u w / (L*e) - target S (Z (k*e)) u w| ≤
    H*(Real.sqrt e + 1/(L*Real.sqrt e) + L*e) at law
  have tE : Z (k*e)=Y (k*ε) := by
    unfold Z
    congr 1
    rw [←mul_assoc,mul_comm a (k:ℝ),mul_assoc,ae]
  have oldOrbit (j : ℕ) : orbit S e p j=orbit D ε p j := by unfold S; rw [orbit_eq,ae]
  have moments : moment S e p k L u w = moment D ε p k L u w := by
    unfold moment
    simp_rw [oldOrbit]
    rfl
  have targ (y : Vec m) : target S y u w = a * target D y u w := by
    change Cone.sigma2 (asCone (physical D a)) y * _ * _ = _
    rw [variance]
    exact (by ring : a*Cone.sigma2 (asCone D) y * inner ℝ u (D.frame y (D.flat.v y)) *
      inner ℝ w (D.frame y (D.flat.v y)) = a*(Cone.sigma2 (asCone D) y *
      inner ℝ u (D.frame y (D.flat.v y)) * inner ℝ w (D.frame y (D.flat.v y))))
  rw [tE,moments,targ,sqrtE] at law
  have divE (X Y : ℝ) : X/(L*e) - a*Y = (X/(L*ε)-Y)/c^2 := by dsimp [a,e]; ring
  rw [divE,abs_div,abs_of_pos (sq_pos_of_pos cp)] at law
  let b := Real.sqrt ε + 1/(L*Real.sqrt ε) + L*ε
  have lp : 0<(L:ℝ) := by exact_mod_cast hL
  have cs : 1≤c^2 := by nlinarith [sq_nonneg (c-1)]
  have cc : c≤c^2 := by nlinarith only [mul_nonneg cp.le (sub_nonneg.mpr hc)]
  have inverse : 1/((L:ℝ)*(c*Real.sqrt ε)) ≤ 1/(L*Real.sqrt ε) := by
    apply one_div_le_one_div_of_le (mul_pos lp δp)
    gcongr
    exact le_mul_of_one_le_left δp.le hc
  have major : c*Real.sqrt ε + 1/(L*(c*Real.sqrt ε)) + L*e ≤ c^2*b := by
    have tiny := le_mul_of_one_le_left (show 0≤1/((L:ℝ)*Real.sqrt ε) by positivity) cs
    dsimp [b,e]
    nlinarith only [inverse.trans tiny,mul_le_mul_of_nonneg_right cc δp.le]
  exact ((div_le_iff₀ (sq_pos_of_pos cp)).mp law).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left major hH.le) (sq_nonneg c)).trans_eq (by ring))

#print axioms restart_window
end EoS.R5.FermiCore.Rescale

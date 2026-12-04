module
public import EoS.R5FermiRestartAction
public import EoS.R5FermiRestartClock
public import EoS.R5FermiAdaptedPrefix

/-! R5-04. Target: a true physical chart segment can restart with any
bounded positive scaled amplitude. Progress: use the frozen theorem at a
larger entrance unit and return every endpoint bound to the original units.
Next: transport these bounds at the fixed reference-time chart boundaries. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.Rescale
open Flat (Vec Pt)
open Filter Set
open scoped ContDiff Topology InnerProductSpace
variable {m q d : ℕ}

theorem restart_prefix (hm : 1≤m) (D : Data m q d) (ad : Adapted D)
    (core : Cone.CoreFor (fun D => Cone.SplitAdmissible D.flat D.remainder))
    {T : ℝ} {Y : ℝ → Vec m} (hT : 0≤T) (flow : Cone.Flow (asCone D) T Y)
    {G B c low : ℝ} (gain : ∀ t∈Icc 0 T, Real.exp (∫ x in (0:ℝ)..t, Cone.kappa (asCone D) (Y x)) ≤ G)
    (hB : 0≤B) (hc : 1≤c) (hl : 0<low) (hlc : low≤c) :
    ∃ C μ : ℝ, 1≤C ∧ 0<μ ∧ ∀ ε p, 0<ε → ε≤μ → p∈D.chart.source →
      ‖p.1-Y 0‖≤B*Real.sqrt ε → ‖Flat.perp D.flat p.1 p.2‖≤B*ε →
      low*Real.sqrt ε ≤ Flat.amplitude D.flat ε p → Flat.amplitude D.flat ε p ≤ c*Real.sqrt ε →
      ∀ k : ℕ, k*ε≤T → let z := orbit D ε p k; let q := D.chart.symm z
      z∈D.chart.target ∧ q.1∈Cone.Confinement.regular (asCone D) ∧
      ‖q.1-Y (k*ε)‖≤C*Real.sqrt ε ∧ ‖q.2‖≤C*Real.sqrt ε ∧
      ‖Flat.perp D.flat q.1 q.2‖≤C*ε ∧
      1/C≤Cone.Confinement.ampPhase (asCone D) ε q ∧ Cone.Confinement.ampPhase (asCone D) ε q≤C ∧
      |Cone.action (asCone D) ε q-Cone.action (asCone D) ε p *
        Real.exp (∫ t in (0:ℝ)..(k*ε), Cone.kappa (asCone D) (Y t))|≤C*Real.sqrt ε := by
  let a := 1/c^2
  let S := physical D a
  let Z (t : ℝ) := Y (a*t)
  have cp : 0<c := by linarith
  have ap : 0<a := by dsimp [a]; positivity
  have ca : a*c^2=1 := by dsimp [a]; field_simp
  have cc : c≤c^2 := by nlinarith only [mul_nonneg cp.le (sub_nonneg.mpr hc)]
  have clock (t : ℝ) : a*(c^2*t)=t := by rw [←mul_assoc,ca,one_mul]
  have F : Cone.Flow (asCone S) (c^2*T) Z := by
    simpa [Z,zero_add] using flow_segment D (a:=a) (u:=0) (h:=c^2*T) flow ap le_rfl (by rw [clock,zero_add])
  have integral (t : ℝ) : (∫ x in (0:ℝ)..t, Cone.kappa (asCone S) (Z x)) =
      ∫ x in (0:ℝ)..(a*t), Cone.kappa (asCone D) (Y x) := by
    simpa [S,Z] using integral_rate D Y a 0 0 t
  have gainS (t : ℝ) (ht : t∈Icc 0 (c^2*T)) : Real.exp (∫ x in (0:ℝ)..t, Cone.kappa (asCone S) (Z x)) ≤ G := by
    rw [integral]
    exact gain _ ⟨mul_nonneg ap.le ht.1,(mul_le_mul_of_nonneg_left ht.2 ap.le).trans_eq (clock T)⟩
  let M := Real.log (c/low)
  obtain ⟨L,μ,hL,hμ,law⟩ := adapted_prefix hm S ad core (mul_nonneg (sq_nonneg c) hT)
    F gainS hB (show 0≤M from Real.log_nonneg ((one_le_div hl).mpr hlc))
  let C := L*c^2
  have lp : 0<L := zero_lt_one.trans_le hL
  have small : L*c≤C := mul_le_mul_of_nonneg_left cc lp.le
  have lc : L≤C := le_mul_of_one_le_right lp.le (hc.trans cc)
  refine ⟨C,μ/c^2,hL.trans lc,by positivity,?_⟩
  intro ε p he hsmall src yb st lo up k hk
  let e := c^2*ε
  have ep : 0<e := mul_pos (sq_pos_of_pos cp) he
  have ae : a*e=ε := clock ε
  have sqrtE : Real.sqrt e = c*Real.sqrt ε := by unfold e; rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq cp.le]
  have mem : p.1∈D.flat.openSet := (D.source_eq ▸ src).1
  obtain ⟨E,E0,EM,entry⟩ := enter_units D hc he hl p (Y 0) B hB mem yb st ⟨lo,up⟩
  have start : Z 0 = Y 0 := by simp [Z]
  rw [← start] at entry
  have bound (j : ℕ) (hj : (j:ℝ)*ε≤T) := law e E p ep
    (by simpa [e,mul_comm] using (le_div_iff₀ (sq_pos_of_pos cp)).mp hsmall) E0 EM entry j
    (by dsimp [e]; nlinarith only [mul_le_mul_of_nonneg_left hj (sq_nonneg c)])
  have atZero := bound 0 (by simpa using hT)
  have oldOrbit (j : ℕ) : orbit S e p j=orbit D ε p j := by unfold S; rw [orbit_eq,ae]
  have tE (j : ℕ) : a*(j*e)=j*ε := by rw [←mul_assoc,mul_comm a (j:ℝ),mul_assoc,ae]
  have ze : (S.chart.symm (orbit S e p 0))=p := by
    change D.chart.symm ((gd S e)^[0] (D.chart p))=p
    exact D.chart.left_inv src
  dsimp only at atZero
  rw [ze] at atZero
  have regular {u : Vec m} (h : u∈Cone.Confinement.regular (asCone S)) : u∈Cone.Confinement.regular (asCone D) := by
    refine ⟨h.1,?_,h.2.2⟩
    have old := h.2.1
    change 0<Robust.b (reference (physical D a)) u at old
    rw [drive] at old
    exact (mul_pos_iff_of_pos_left ap).mp old
  have rp := regular atZero.2.1
  let z := orbit D ε p k
  let v := D.chart.symm z
  have step := bound k hk
  dsimp only at step
  rw [oldOrbit] at step
  change z∈D.chart.target ∧ v.1∈Cone.Confinement.regular (asCone S) ∧
    ‖v.1-Y (a*(k*e))‖≤L*Real.sqrt e ∧ ‖v.2‖≤L*Real.sqrt e ∧
    ‖Flat.perp D.flat v.1 v.2‖≤L*e ∧
    1/L≤Cone.Confinement.ampPhase (asCone S) e v ∧ Cone.Confinement.ampPhase (asCone S) e v≤L ∧
    |Cone.action (asCone S) e v-Cone.action (asCone S) e p *
      Real.exp (∫ t in (0:ℝ)..(k*e), Cone.kappa (asCone S) (Z t))|≤L*Real.sqrt e at step
  obtain ⟨tz,rr,b,n,w,l,u,A⟩ := step
  have rv := regular rr
  have eqA : Flat.amplitude S.flat e v = Flat.amplitude D.flat ε v := (amplitude D a e v).trans (by rw [ae])
  change 1/L ≤ Flat.amplitude S.flat e v / Real.sqrt e at l
  change Flat.amplitude S.flat e v / Real.sqrt e ≤ L at u
  rw [eqA,sqrtE] at l u
  have δp := Real.sqrt_pos.mpr he
  have ampv : 0<Flat.amplitude D.flat ε v := (div_pos_iff_of_pos_right (mul_pos cp δp)).mp
    ((one_div_pos.mpr lp).trans_le l)
  have ampp : 0<Flat.amplitude D.flat ε p := (mul_pos hl δp).trans_le lo
  have aV := physical_area_units D cp he v rv.2.1 rv.2.2 ampv
  have aP := physical_area_units D cp he p rp.2.1 rp.2.2 ampp
  rw [aV,aP,integral,tE] at A
  rw [tE,sqrtE,←mul_assoc] at b
  rw [sqrtE,←mul_assoc] at n
  have ampL : 1/L≤Flat.amplitude D.flat ε v/Real.sqrt ε := l.trans
    (div_le_div_of_nonneg_left ampv.le δp (le_mul_of_one_le_left δp.le hc))
  have ampU : Flat.amplitude D.flat ε v/Real.sqrt ε ≤ L*c := by
    apply (div_le_iff₀ δp).mpr
    simpa only [mul_assoc] using (div_le_iff₀ (mul_pos cp δp)).mp u
  have drift : |Cone.action (asCone D) ε v - Cone.action (asCone D) ε p *
      Real.exp (∫ t in (0:ℝ)..(k*ε), Cone.kappa (asCone D) (Y t))| ≤ C*Real.sqrt ε := by
    rw [sqrtE] at A
    rw [show ∀ x y g : ℝ, x/c-y/c*g=(x-y*g)/c by intros; ring,abs_div,abs_of_pos cp] at A
    exact ((div_le_iff₀ cp).mp A).trans_eq (by dsimp [C]; ring)
  exact ⟨tz,rv,b.trans (mul_le_mul_of_nonneg_right small δp.le),n.trans (mul_le_mul_of_nonneg_right small δp.le),
    w.trans_eq (by dsimp [C,e]; ring),(one_div_le_one_div_of_le lp lc).trans ampL,ampU.trans small,drift⟩

#print axioms restart_prefix
end EoS.R5.FermiCore.Rescale

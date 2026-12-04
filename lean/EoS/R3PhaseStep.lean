module

public import EoS.R3AveragingStatement
public import EoS.R3Geometry
public import EoS.R3TrackingLocal

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open EoS.Sliding (Point)
open Set

def phaseB (p : Point) := 1+p.z
def phaseL (t : ℝ) (p : Point) := Real.log (|p.x|/t)
def phaseU (t : ℝ) (p : Point) := p.r/t

theorem phase_next_x_ne_zero (A : ℝ → ℝ) (ε : ℝ) (p : Point) (hn : p.x ≠ 0) :
    (next A ε p).x ≠ 0 := by
  apply mul_ne_zero (neg_ne_zero.mpr ?_) hn
  nlinarith [sq_nonneg (A p.z*p.r+1/2)]

theorem phase_square {t : ℝ} (p : Point) (ht : 0 < t) (hn : p.x ≠ 0) :
    p.x^2 = t^2 * Real.exp (2*phaseL t p) := by
  rw [two_mul,Real.exp_add,phaseL,Real.exp_log (div_pos (abs_pos.mpr hn) ht)]
  field_simp
  nlinarith only [sq_abs p.x]

private def forcing (t a d b l u : ℝ) :=
  (d*b+a)*u - d*u*(1+2*a*t*u)*Real.exp (2*l)/2

private def majorant (v : Fin 6 → ℝ) :=
  let t := v 0
  let a := v 1
  let d := v 2
  let b := v 3
  let l := v 4
  let u := v 5
  2+|a*u|+|forcing t a d b l u|+
    |-a^2*u*Real.exp (2*l)|+|a^2*u^2/2|+4*|a*u|^3

/-- Required second-order phase expansion of a recurrence on compact sets. -/
def PhaseStepFor (F : (ℝ → ℝ) → ℝ → Point → Point) (A : ℝ → ℝ) : Prop :=
  ∀ cap : ℝ, 1 ≤ cap →
    ∃ B : ℝ, 2 ≤ B ∧ cap ≤ B ∧ ∀ (t : ℝ) (p : Point),
    0 < t → t ≤ 1/B → p.x ≠ 0 → |phaseB p| ≤ cap →
    |phaseL t p| ≤ cap → |phaseU t p| ≤ cap →
    let n := F A (t^2) p
    let b := phaseB p
    let l := phaseL t p
    let u := phaseU t p
    let a := A p.z
    ∃ w j : ℝ, phaseB n = b+t^2*w ∧ phaseL t n = l+t*a*u+t^2*j ∧
      phaseU t n = u+t*a*drive b l+t^2*(-a^2*u*Real.exp (2*l)) ∧
      |w| ≤ B ∧ |j| ≤ B ∧ |-a^2*u*Real.exp (2*l)| ≤ B ∧
      |w-1| ≤ B*t ∧ |j-a^2*u^2/2| ≤ B*t ∧ |A n.z-a| ≤ B*t^2

theorem phase_step (A : ℝ → ℝ) (hA : Good A) (cap : ℝ) (hcap : 1 ≤ cap) :
    ∃ B : ℝ, 2 ≤ B ∧ cap ≤ B ∧ ∀ (t : ℝ) (p : Point),
    0 < t → t ≤ 1/B → p.x ≠ 0 → |phaseB p| ≤ cap →
    |phaseL t p| ≤ cap → |phaseU t p| ≤ cap →
    let n := next A (t^2) p
    let b := phaseB p
    let l := phaseL t p
    let u := phaseU t p
    let a := A p.z
    ∃ w j : ℝ, phaseB n = b+t^2*w ∧ phaseL t n = l+t*a*u+t^2*j ∧
      phaseU t n = u+t*a*drive b l+t^2*(-a^2*u*Real.exp (2*l)) ∧
      |w| ≤ B ∧ |j| ≤ B ∧ |-a^2*u*Real.exp (2*l)| ≤ B ∧
      |w-1| ≤ B*t ∧ |j-a^2*u^2/2| ≤ B*t ∧ |A n.z-a| ≤ B*t^2 := by
  let box : Set (Fin 6 → ℝ) := Icc (fun _ => -(cap+2)) (fun _ => cap+2)
  have hc : Continuous majorant := by unfold majorant forcing; fun_prop
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact box).bddAbove_image hc.continuousOn
  let B := max (cap+2) M
  have hB : cap+2 ≤ B := le_max_left _ _
  have hBp : 0 < B := by linarith
  refine ⟨B,by linarith,by linarith,?_⟩
  intro t p ht htB hn hb hl hu n b l u a
  let d := deriv A p.z
  let v : Fin 6 → ℝ := ![t,a,d,b,l,u]
  have ha := hA.2 p.z
  change 1/2 ≤ a ∧ a ≤ 2 ∧ |d| ≤ 1 at ha
  have htB' := (le_div_iff₀ hBp).mp htB
  have ht1 : t ≤ 1 := by nlinarith only [htB', mul_nonneg ht.le (show 0 ≤ B-1 by linarith)]
  have vv : ∀ i, |v i| ≤ cap+2 := by
    intro i
    fin_cases i
    · change |t| ≤ _; rw [abs_of_pos ht]; linarith
    · change |a| ≤ _; rw [abs_of_pos (by linarith : 0 < a)]; linarith
    · change |d| ≤ _; linarith [ha.2.2]
    · change |phaseB p| ≤ _; linarith
    · change |phaseL t p| ≤ _; linarith
    · change |phaseU t p| ≤ _; linarith
  have hvb : v ∈ box := ⟨fun i => (abs_le.mp (vv i)).1, fun i => (abs_le.mp (vv i)).2⟩
  have overall := (hM (mem_image_of_mem majorant hvb)).trans (le_max_right _ _ : M ≤ B)
  change 2+|a*u|+|forcing t a d b l u|+|-a^2*u*Real.exp (2*l)|+|a^2*u^2/2|+4*|a*u|^3 ≤ B at overall
  have hp0 := abs_nonneg (a*u)
  have hp1 := abs_nonneg (forcing t a d b l u)
  have hp2 := abs_nonneg (-a^2*u*Real.exp (2*l))
  have hp3 := abs_nonneg (a^2*u^2/2)
  have hp4 : 0 ≤ |a*u|^3 := by positivity
  have hau : |a*u| ≤ B := by linarith
  have hsmall : |t*(a*u)| ≤ 1 := by rw [abs_mul,abs_of_pos ht]; nlinarith only [htB',mul_le_mul_of_nonneg_left hau ht.le]
  let w := 1+t*forcing t a d b l u
  let s := t*(a*u)
  let m := 1+s+s^2
  let j := (Real.log m-s)/t^2
  have hr : p.r = t*u := by dsimp [u,phaseU]; field_simp
  have hx := phase_square p ht hn
  change p.x^2 = t^2*Real.exp (2*l) at hx
  have eqb : phaseB n = b+t^2*w := by
    dsimp only [n,next,phaseB,b,w,forcing,a,d]
    rw [hr,hx]; ring
  have hmpos : 0 < m := by dsimp [m]; nlinarith [sq_nonneg (s+1/2)]
  have eqx : n.x = -m*p.x := by dsimp [n,next,m,s,a]; rw [hr]; ring
  have eql : phaseL t n = l+t*a*u+t^2*j := by
    dsimp only [phaseL,l]
    rw [eqx,abs_mul,abs_neg,abs_of_pos hmpos,
      show m*|p.x|/t=m*(|p.x|/t) by ring,Real.log_mul hmpos.ne' (div_pos (abs_pos.mpr hn) ht).ne']
    dsimp [j,s]; field_simp; ring
  have equ : phaseU t n = u+t*a*drive b l+t^2*(-a^2*u*Real.exp (2*l)) := by
    change (p.r+a*(t^2*b-p.x^2/2)-a^2*p.r*p.x^2)/t = _
    rw [hr,hx]; dsimp [drive]; field_simp; ring
  have hjerr : |j-a^2*u^2/2| ≤ (4*|a*u|^3)*t := by
    have hh := log_quadratic_remainder hsmall
    have hrew : j-a^2*u^2/2 = (Real.log m-s-s^2/2)/t^2 := by
      dsimp [j,s]; field_simp
    rw [hrew,abs_div,abs_of_nonneg (sq_nonneg t),div_le_iff₀ (sq_pos_of_pos ht)]
    change |Real.log m-s-s^2/2| ≤ 4*|s|^3 at hh
    rw [show |s|=t*|a*u| by dsimp [s]; rw [abs_mul,abs_of_pos ht]] at hh
    nlinarith only [hh]
  have hwerr : |w-1| ≤ B*t := by
    dsimp [w]; rw [add_sub_cancel_left,abs_mul,abs_of_pos ht]
    nlinarith only [mul_le_mul_of_nonneg_right (show |forcing t a d b l u| ≤ B by linarith) ht.le]
  have hwB : |w| ≤ B := by
    dsimp [w]
    have h1 := abs_add_le 1 (t*forcing t a d b l u)
    rw [abs_mul,abs_of_pos ht,abs_one] at h1
    nlinarith only [h1,mul_le_mul_of_nonneg_right ht1 hp1,overall,hp0,hp2,hp3,hp4]
  have hjB : |j| ≤ B := by
    have h1 := abs_add_le (j-a^2*u^2/2) (a^2*u^2/2)
    rw [sub_add_cancel] at h1
    nlinarith only [h1,hjerr,mul_le_mul_of_nonneg_left ht1 (show 0 ≤ 4*|a*u|^3 by positivity),
      overall,hp0,hp1,hp2]
  refine ⟨w,j,eqb,eql,equ,hwB,hjB,by linarith,hwerr,
    hjerr.trans (mul_le_mul_of_nonneg_right (by linarith) ht.le),?_⟩
  obtain ⟨s',hs',hslope⟩ := slope_secant hA p.z n.z
  have dz : n.z-p.z = t^2*w := by dsimp [phaseB,b] at eqb; linarith
  change |A n.z-A p.z| ≤ _
  rw [hslope,add_sub_cancel_left,dz,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwB (sq_nonneg t)) (abs_nonneg s')
  have h2 := mul_le_mul_of_nonneg_right hs' (show 0 ≤ t^2*B by positivity)
  nlinarith only [h1,h2]

end EoS.R3.Action

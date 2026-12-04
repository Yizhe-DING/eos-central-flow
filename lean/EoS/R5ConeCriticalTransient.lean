module
public import EoS.R5ConeCriticalLog

/- Goal: apply the log phase estimate to a true update with an unprepared
   stable transient. Progress: retain the geometric entry error explicitly.
   Next: feed in the signed normal projection and the cone slaving estimate. -/
@[expose] public section
noncomputable section
namespace EoS.R5.CriticalLog
open R3.Action R4.Action Set
open scoped ContDiff

def changed (t c x : ℝ) := x+t*c*x^2

def withTransient (s t u : ℝ) (v : Inputs) := changed t
  (quadraticChange t (v .sharp) (v .quadratic)+t^2*v .coordMove) (shiftedNext t v+s*u)

/-- The extra unsigned scale s bounds the normalized critical displacement
    of the stable entrance layer. Its coefficient can take either sign.
    For s=t²ρᵏ this gives the summable error that pair cancellation alone
    cannot supply at the entrance. -/
theorem transient_phase {S : Set Inputs} (hs : IsCompact S) (hx : ∀ v ∈ S, v .x ≠ 0) (A : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t s u v, 0 ≤ t → t ≤ 1/L → 0 ≤ s → s ≤ t → |u| ≤ A → v ∈ S →
      let X := current t v
      let Y := withTransient s t u v
      let Q := Real.exp (2*Real.log X)
      let p := v .sharp
      let c := -(v .cubic+(v .quadratic)^2)
      let d := -v .tilt-2*v .quadratic*v .center
      X*Y < 0 ∧ |Real.log Y-Real.log X-t*p-t^2*(c*Q+d-p^2/2)| ≤ L*(t^3+s) := by
  obtain ⟨B,hB,base⟩ := uniform_phase hs hx
  let K := Icc 0 (1/B) ×ˢ (S ×ˢ Icc (-A) A)
  have hk : IsCompact K := isCompact_Icc.prod (hs.prod isCompact_Icc)
  let U := {z : ℝ × (ℝ × Inputs × ℝ) |
    current z.2.1 z.2.2.1 * withTransient z.1 z.2.1 z.2.2.2 z.2.2.1 < 0 ∧ next z.2.1 z.2.2.1 ≠ 0}
  let X (z : ℝ × (ℝ × Inputs × ℝ)) := current z.2.1 z.2.2.1
  let Y (z : ℝ × (ℝ × Inputs × ℝ)) := withTransient z.1 z.2.1 z.2.2.2 z.2.2.1
  let Z (z : ℝ × (ℝ × Inputs × ℝ)) := next z.2.1 z.2.2.1
  have sX : ContDiff ℝ ∞ X := by unfold X current quadraticChange; fun_prop
  have sY : ContDiff ℝ ∞ Y := by unfold Y withTransient changed shiftedNext quadraticChange mult; fun_prop
  have sZ : ContDiff ℝ ∞ Z := by unfold Z next shiftedNext quadraticChange mult; fun_prop
  have op : IsOpen U := (isOpen_lt (sX.continuous.mul sY.continuous) continuous_const).inter
    (isOpen_ne_fun sZ.continuous continuous_const)
  have Y0 (t u : ℝ) (v : Inputs) : withTransient 0 t u v=next t v := by simp [withTransient,changed,next]
  have mem (p : ℝ × Inputs × ℝ) (hp : p ∈ K) : (0,p) ∈ U := by
    have h := (base p.1 p.2.1 hp.1.1 hp.1.2 hp.2.1).1
    have n : next p.1 p.2.1 ≠ 0 := by intro n; rw [n,mul_zero] at h; exact (lt_irrefl _ h)
    exact ⟨by simpa only [Y0] using h,n⟩
  have yn : ∀ z ∈ U, Y z ≠ 0 := by
    intro z hz n
    have h : X z*Y z < 0 := hz.1
    rw [n,mul_zero] at h; exact (lt_irrefl _ h)
  have zn : ∀ z ∈ U, Z z ≠ 0 := fun _ hz => hz.2
  let f (z : ℝ × (ℝ × Inputs × ℝ)) := Real.log (Y z)-Real.log (Z z)
  have sm : ContDiffOn ℝ ∞ f U := (sY.contDiffOn.log yn).sub (sZ.contDiffOn.log zn)
  obtain ⟨D,hD,law⟩ := compact_flat op hk mem sm 1 (by
    intro p hp j hj
    have : j=0 := by omega
    subst j
    simp only [timeJet,f,Y,Z,Y0,sub_self])
  refine ⟨B+D,by linarith,?_⟩
  intro t s u v ht htL hsn hst hu hv cur out Q p c d
  have tb := htL.trans (one_div_le_one_div_of_le (by linarith : 0 < B) (by linarith))
  have sd := hst.trans (htL.trans (one_div_le_one_div_of_le (by linarith : 0 < D) (by linarith)))
  have member : (t,v,u) ∈ K := ⟨⟨ht,tb⟩,hv,abs_le.mp hu⟩
  obtain ⟨h,hh⟩ := law s (t,v,u) hsn sd member
  have er := (base t v ht tb hv).2
  refine ⟨h.1,?_⟩
  let old := Real.log (next t v)-Real.log cur-t*p-t^2*(c*Q+d-p^2/2)
  let dif := Real.log out-Real.log (next t v)
  change |old| ≤ B*t^3 at er
  change |dif| ≤ D*s^1 at hh
  rw [pow_one] at hh
  rw [show Real.log out-Real.log cur-t*p-t^2*(c*Q+d-p^2/2)=dif+old by dsimp [old,dif]; ring]
  nlinarith only [abs_add_le dif old,hh,er,mul_nonneg (by linarith : 0 ≤ B) hsn,mul_nonneg (by linarith : 0 ≤ D) (pow_nonneg ht 3)]

/-- Readable scalar inputs for the physical update. The residual may include
    a stable boundary-layer term of size t³θ in the unscaled amplitude. -/
theorem physical_phase {K : ℝ} (hK : 1 ≤ K) : ∃ L : ℝ, 1 ≤ L ∧
    ∀ t θ x y p A B D β β' c' : ℝ, 0 < t → t ≤ 1/L → 0 ≤ θ → θ ≤ 1 →
    1/K ≤ |x| → |x| ≤ K → |p| ≤ K → |A| ≤ K → |B| ≤ K → |D| ≤ K → |β| ≤ K →
    |β'-β| ≤ K*t^2 → |c'-quadraticChange t p A| ≤ K*t^2 →
    let raw := t*x+t^2*β
    let m := mult t p
    |y-(m*raw+A*raw^2+B*raw^3+t^2*((1-m)*β+D*raw))| ≤ K*(t^4+t^3*θ) →
    let X := changed t (quadraticChange t p A) x
    let Y := changed t c' (y/t-t*β')
    let Q := Real.exp (2*Real.log X)
    X*Y < 0 ∧ |Real.log Y-Real.log X-t*p-t^2*(-(B+A^2)*Q-D-2*A*β-p^2/2)| ≤ L*(t^3+t^2*θ) := by
  let S : Set Inputs := Set.pi univ (fun _ => Icc (-K) K) ∩ {v | 1/K ≤ |v .x|}
  have hs : IsCompact S := (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
    (isClosed_le continuous_const (continuous_apply Slot.x).abs)
  have kp : 0 < K := by linarith
  have nonzero (v : Inputs) (hv : v ∈ S) : v .x ≠ 0 := abs_pos.mp ((one_div_pos.mpr kp).trans_le hv.2)
  obtain ⟨L,hL,law⟩ := transient_phase hs nonzero K
  refine ⟨L,hL,?_⟩
  intro t θ x y p A B D β β' c' ht htL hθ θ1 xlow xhigh hp hA hB hD hβ βchange cchange raw m rem X Y Q
  let scale := t^4+t^3*θ
  have pos : 0 < scale := by dsimp [scale]; positivity
  let ideal := m*raw+A*raw^2+B*raw^3+t^2*((1-m)*β+D*raw)
  let r := (y-ideal)/scale
  have hr : |r| ≤ K := by rw [show |r|=|y-ideal|/scale by simp [r,abs_div,abs_of_pos pos]]; exact (div_le_iff₀ pos).mpr rem
  let bc := (β'-β)/t^2
  let cc := (c'-quadraticChange t p A)/t^2
  have bcb : |bc| ≤ K := by dsimp [bc]; rw [abs_div,abs_of_pos (sq_pos_of_pos ht)]; exact (div_le_iff₀ (sq_pos_of_pos ht)).mpr βchange
  have ccb : |cc| ≤ K := by dsimp [cc]; rw [abs_div,abs_of_pos (sq_pos_of_pos ht)]; exact (div_le_iff₀ (sq_pos_of_pos ht)).mpr cchange
  let v : Inputs := fun i => match i with
    | .x => x | .sharp => p | .quadratic => A | .cubic => B | .tilt => D
    | .center => β | .residual => r | .centerMove => bc | .coordMove => cc
  have member : v ∈ S := by
    refine ⟨?_,xlow⟩
    intro i _
    cases i <;> apply abs_le.mp <;> assumption
  have t1 : t ≤ 1 := htL.trans ((div_le_iff₀ (by linarith : 0 < L)).mpr (by simpa using hL))
  have sts : t^2*θ ≤ t := by nlinarith only [mul_le_mul_of_nonneg_left θ1 (sq_nonneg t),mul_le_mul_of_nonneg_left t1 ht.le]
  have h := law t (t^2*θ) r v ht.le htL (by positivity) sts hr member
  have bce : t^2*bc=β'-β := by dsimp [bc]; field_simp [ht.ne']
  have cce : t^2*cc=c'-quadraticChange t p A := by dsimp [cc]; field_simp [ht.ne']
  have res : scale*r=y-ideal := by dsimp [r]; field_simp [pos.ne']
  have yeq : shiftedNext t v+(t^2*θ)*r=y/t-t*β' := by
    change m*(x+t*β)+t*((1-m)*β+A*(x+t*β)^2)+t^2*(B*(x+t*β)^3+D*(x+t*β))+t^3*r-t*(β+t^2*bc)+(t^2*θ)*r = _
    rw [bce]
    dsimp [scale,ideal,raw] at res
    field_simp [ht.ne']
    linear_combination res
  have translated : withTransient (t^2*θ) t r v = Y := by
    unfold withTransient
    rw [yeq]
    change changed t (quadraticChange t p A+t^2*cc) _ = _
    rw [cce,add_sub_cancel]
  change current t v*withTransient (t^2*θ) t r v < 0 ∧ _ at h
  rw [translated] at h
  have alpha : current t v=X := rfl
  rw [alpha] at h
  refine ⟨h.1,?_⟩
  convert h.2 using 1
  congr 2
  dsimp [v,Q]
  ring

#print axioms transient_phase
#print axioms physical_phase
end EoS.R5.CriticalLog

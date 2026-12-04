module
public import EoS.R4ActionDefect

/- Goal: normal critical log jet, allowing moving first center and cubic
   coordinates; progress: exact pointwise scalar factorization on bounded
   scaled inputs. Next: substitute the cone's actual critical projections. -/
@[expose] public section
noncomputable section
namespace EoS.R5.CriticalLog
open R3.Action R4.Action Set Filter
open scoped ContDiff Topology

/-- x is in units of √ε and is already relative to the first-order center.
    Raw normal input in those units is x+tβ. The three remainder slots are
    the order-three raw error, order-two center drift, and order-two drift
    of the quadratic coordinate coefficient. -/
inductive Slot | x | sharp | quadratic | cubic | tilt | center | residual | centerMove | coordMove
  deriving DecidableEq, Fintype
abbrev Inputs := Slot → ℝ

def mult (t p : ℝ) := -1-t*p

/-- The order-one Taylor polynomial of −A/(m²−m) at m=−1, m=−1−tp.
    It suffices through cubic physical amplitude and has no singularities. -/
def quadraticChange (t p A : ℝ) := -A/2+t*(3*A*p/4)

def shiftedNext (t : ℝ) (v : Inputs) :=
  let x := v .x+t*v .center
  let m := mult t (v .sharp)
  m*x+t*((1-m)*v .center+v .quadratic*x^2)+t^2*(v .cubic*x^3+v .tilt*x)+t^3*v .residual -
    t*(v .center+t^2*v .centerMove)

def current (t : ℝ) (v : Inputs) :=
  v .x+t*quadraticChange t (v .sharp) (v .quadratic)*(v .x)^2

def next (t : ℝ) (v : Inputs) :=
  let x := shiftedNext t v
  x+t*(quadraticChange t (v .sharp) (v .quadratic)+t^2*v .coordMove)*x^2

def secondCoefficient (v : Inputs) :=
  -(v .cubic+(v .quadratic)^2)*(v .x)^2-v .tilt-2*v .quadratic*v .center-(v .sharp)^2/2

/-- The post-quadratic-change log increment has the physical cubic
    coefficient −B−A², including the −9φ² term. -/
theorem log_jet (v : Inputs) (hx : v .x ≠ 0) :
    Jet2 (fun t => Real.log (next t v)-Real.log (current t v)) 0 (v .sharp) (2*secondCoefficient v) := by
  let T := Jet2.time
  let k := Jet2.const
  let raw := (k (v .x)).add (T.mul (k (v .center)))
  let m := (k (-1)).sub (T.mul (k (v .sharp)))
  let c := (k (-(v .quadratic)/2)).add (T.mul (k (3*v .quadratic*v .sharp/4)))
  let raw3 := raw.sq.mul raw
  let t3 := T.sq.mul T
  let lin := m.mul raw
  let quad := T.mul ((((k 1).sub m).mul (k (v .center))).add ((k (v .quadratic)).mul raw.sq))
  let cubic := T.sq.mul (((k (v .cubic)).mul raw3).add ((k (v .tilt)).mul raw))
  let shift := T.mul ((k (v .center)).add (T.sq.mul (k (v .centerMove))))
  let x := ((((lin.add quad).add cubic).add (t3.mul (k (v .residual)))).sub shift)
  let X := (k (v .x)).add ((T.mul c).mul ((k (v .x)).sq))
  let Y := x.add ((T.mul (c.add (T.sq.mul (k (v .coordMove))))).mul x.sq)
  have jl := (Y.log (by simpa using hx)).sub (X.log (by simpa using hx))
  convert jl using 1
  · funext t
    dsimp [next,shiftedNext,current,quadraticChange,mult]
    congr 1
  all_goals try dsimp only [secondCoefficient]
  all_goals simp only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,sub_zero,
      one_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,neg_one_mul,Real.log_neg_eq_log,sub_self]
  all_goals (field_simp [hx]; ring)

private def domain : Set (ℝ × Inputs) := {y | current y.1 y.2 ≠ 0 ∧ next y.1 y.2 ≠ 0 ∧ current y.1 y.2 * next y.1 y.2 < 0}
private def defect (y : ℝ × Inputs) := Real.log (next y.1 y.2)-Real.log (current y.1 y.2)-
  y.1*y.2 .sharp-y.1^2*secondCoefficient y.2

/-- Uniform physical log phase expansion on bounded, nonzero centered
    amplitudes. Inputs can vary arbitrarily from step to step inside S.
    No derivative or continuity of the actual remainder along an orbit
    is assumed. The polynomial coordinate is uniformly away from a sign
    crossing at each individual step. -/
theorem uniform_log {S : Set Inputs} (hs : IsCompact S) (hx : ∀ v ∈ S, v .x ≠ 0) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t v, 0 ≤ t → t ≤ 1/L → v ∈ S →
      current t v ≠ 0 ∧ next t v ≠ 0 ∧ current t v * next t v < 0 ∧
      |Real.log (next t v)-Real.log (current t v)-t*v .sharp-t^2*secondCoefficient v| ≤ L*t^3 := by
  have ss : ContDiff ℝ ∞ (fun y : ℝ × Inputs => shiftedNext y.1 y.2) := by
    unfold shiftedNext mult; fun_prop
  have sb : ContDiff ℝ ∞ (fun y : ℝ × Inputs => current y.1 y.2) := by
    unfold current quadraticChange; fun_prop
  have sn : ContDiff ℝ ∞ (fun y : ℝ × Inputs => next y.1 y.2) := by
    unfold next quadraticChange; fun_prop
  have op : IsOpen domain := (isOpen_ne_fun sb.continuous continuous_const).inter
    ((isOpen_ne_fun sn.continuous continuous_const).inter (isOpen_lt (sb.continuous.mul sn.continuous) continuous_const))
  have inside (v : Inputs) (hv : v ∈ S) : (0,v) ∈ domain := by
    have nz := hx v hv
    change current 0 v ≠ 0 ∧ next 0 v ≠ 0 ∧ current 0 v * next 0 v < 0
    simp [current,next,shiftedNext,mult,nz,mul_self_pos.mpr nz]
  have smooth : ContDiffOn ℝ ∞ defect domain := by
    have lm := sn.contDiffOn.log (fun z hz => hz.2.1 : ∀ z ∈ domain, next z.1 z.2 ≠ 0)
    have lp := sb.contDiffOn.log (fun z hz => hz.1 : ∀ z ∈ domain, current z.1 z.2 ≠ 0)
    change ContDiffOn ℝ ∞ (fun z : ℝ × Inputs => Real.log (next z.1 z.2)-Real.log (current z.1 z.2)-z.1*z.2 .sharp-z.1^2*secondCoefficient z.2) domain
    have cf : ContDiff ℝ ∞ secondCoefficient := by unfold secondCoefficient; fun_prop
    have sharp : ContDiffOn ℝ ∞ (fun z : ℝ × Inputs => z.2 Slot.sharp) domain := by fun_prop
    exact ((lm.sub lp).sub (contDiffOn_fst.mul sharp)).sub
      (contDiffOn_fst.pow 2 |>.mul (cf.comp contDiff_snd).contDiffOn)
  obtain ⟨L,hL,law⟩ := compact_flat op hs inside smooth 3 (by
    intro v hv j hj
    have jet := (((log_jet v (hx v hv)).sub (Jet2.time.mul (Jet2.const (v .sharp)))).sub
      (Jet2.time.sq.mul (Jet2.const (secondCoefficient v))))
    have F : Jet2 (fun t => defect (t,v)) 0 0 0 := by
      convert jet using 1 <;> first | rfl | ring
    have at0 := inside v hv
    interval_cases j
    · exact F.val0
    · exact (timeJet_deriv op smooth 0 0 v at0).unique F.first
    · have near : (fun t => timeJet 1 defect (t,v)) =ᶠ[𝓝 0] deriv (fun t => defect (t,v)) := by
        have openT : IsOpen {t : ℝ | (t,v) ∈ domain} := op.preimage (continuous_id.prodMk continuous_const)
        filter_upwards [openT.mem_nhds at0] with t ht using (timeJet_deriv op smooth 0 t v ht).deriv.symm
      exact ((timeJet_deriv op smooth 1 0 v at0).congr_of_eventuallyEq near.symm).unique F.second)
  refine ⟨L,hL,fun t v ht htL hv => ?_⟩
  obtain ⟨h,hh⟩ := law t v ht htL hv
  exact ⟨h.1,h.2.1,h.2.2,hh⟩

/-- The area normal form uses exp(2L) at the corrected physical log phase.
    Replacing the leading amplitude in the cubic term costs only O(t³),
    uniformly through every bounded phase family. -/
theorem uniform_phase {S : Set Inputs} (hs : IsCompact S) (hx : ∀ v ∈ S, v .x ≠ 0) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t v, 0 ≤ t → t ≤ 1/L → v ∈ S →
      let X := current t v
      let Y := next t v
      let Q := Real.exp (2*Real.log X)
      let p := v .sharp
      let c := -(v .cubic+(v .quadratic)^2)
      let d := -v .tilt-2*v .quadratic*v .center
      X*Y < 0 ∧ |Real.log Y-Real.log X-t*p-t^2*(c*Q+d-p^2/2)| ≤ L*t^3 := by
  obtain ⟨A,hA,h⟩ := uniform_log hs hx
  let g (z : ℝ × Inputs) := (z.2 .cubic+(z.2 .quadratic)^2)*((current z.1 z.2)^2-(z.2 .x)^2)
  have sg : ContDiff ℝ ∞ g := by unfold g current quadraticChange; fun_prop
  obtain ⟨B,hB,law⟩ := compact_flat isOpen_univ hs (fun _ _ => mem_univ _) sg.contDiffOn 1 (by
    intro v hv j hj
    have : j = 0 := by omega
    subst j
    simp [timeJet,g,current])
  refine ⟨A+B,by linarith,?_⟩
  intro t v ht hsmall hv X Y Q p c d
  have smallA := hsmall.trans (one_div_le_one_div_of_le (by linarith : 0 < A) (by linarith))
  have smallB := hsmall.trans (one_div_le_one_div_of_le (by linarith : 0 < B) (by linarith))
  obtain ⟨nx,_,sign,err⟩ := h t v ht smallA hv
  have change := (law t v ht smallB hv).2
  have eqQ : Q = X^2 := R4.Action.exp_log_sq nx
  refine ⟨sign,?_⟩
  rw [eqQ]
  let old := Real.log Y-Real.log X-t*p-t^2*secondCoefficient v
  have diff : Real.log Y-Real.log X-t*p-t^2*(c*X^2+d-p^2/2) = old+t^2*g (t,v) := by
    dsimp [old,secondCoefficient,c,d,p,g,X]; ring
  rw [diff]
  change |old| ≤ A*t^3 at err
  have ev := mul_le_mul_of_nonneg_left change (sq_nonneg t)
  have tri := abs_add_le old (t^2*g (t,v))
  rw [abs_mul,abs_of_nonneg (sq_nonneg t)] at tri
  nlinarith only [err,ev,tri]

/-- Base coefficients change at slow order, while the scaled sharpness
    changes at fast order. The chosen polynomial correction then moves
    only at order t². -/
theorem coefficient_moves {M t p p' A A' : ℝ} (hm : 1 ≤ M) (ht : 0 ≤ t) (h1 : t ≤ 1)
    (hp' : |p'| ≤ M) (ha : |A| ≤ M) (da : |A'-A| ≤ M*t^2) (dp : |p'-p| ≤ M*t) :
    |quadraticChange t p' A'-quadraticChange t p A| ≤ (M+2*M^2)*t^2 := by
  have hM : 0 ≤ M := by linarith
  have mult := mul_le_mul da hp' (abs_nonneg _) (by positivity)
  have mult' := mul_le_mul ha dp (abs_nonneg _) hM
  have poly := abs_add_le ((A'-A)*p') (A*(p'-p))
  rw [abs_mul,abs_mul] at poly
  have eq : quadraticChange t p' A'-quadraticChange t p A =
      -(A'-A)/2 + (3*t/4)*((A'-A)*p'+A*(p'-p)) := by dsimp [quadraticChange]; ring
  rw [eq]
  have tri := abs_add_le (-(A'-A)/2) ((3*t/4)*((A'-A)*p'+A*(p'-p)))
  rw [abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*t/4)] at tri
  have v := mul_le_mul_of_nonneg_left (poly.trans (add_le_add mult mult')) (by positivity : 0 ≤ 3*t/4)
  have small := mul_le_mul_of_nonneg_right h1 (show 0 ≤ M^2*t^2 by positivity)
  nlinarith only [da,tri,v,small,mul_nonneg hM (sq_nonneg t),mul_nonneg (sq_nonneg M) (sq_nonneg t)]

#print axioms log_jet
#print axioms uniform_log
#print axioms uniform_phase
#print axioms coefficient_moves
end EoS.R5.CriticalLog

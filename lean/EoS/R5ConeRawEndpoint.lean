module
public import EoS.R5ConeMetricEndpoint

/-! Uniform comparison of the normalized raw pair and the oscillator pair on
compact boxes, allowing arbitrary bounded quadratic changes in the slow jets.
Next transfer the measured defects of an actual trajectory. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric.Coordinates
open R3.Action R4.Action ConeAction.Pair Set Filter
open scoped ContDiff Topology

/-- The physical two-step Taylor polynomial. The momentum slot at this
stage is (s−2)/δ. Only the four measured coordinates require cubic accuracy. -/
def rawEndpoint (t : ℝ) (p : State) (beta : ℝ) (e : State) : State :=
  let a := p .slope
  let b := p .confinement
  let l := p .logAmp
  let P := p .momentum
  let f := drive b l
  let Q := Real.exp (2*l)
  fun i => match i with
    | .slope => quad a 0 (2*(p .slopeSpeed+a*p .sharpHess*f)) t
    | .confinement => quad b 0 (2*(p .confSpeed+a*beta*f)) t
    | .logAmp => quad l (2*P) (a^2*f-P^2+2*p .cubic*Q+2*p .transverse) t
    | .momentum => quad P (2*a^2*f) (-a^2*Q*P) t
    | i => quad (p i) 0 (e i) t

abbrev Params := (State × ℝ) × (State × ℝ)
def measuredSlot : Fin 4 → Slot := ![.slope,.confinement,.logAmp,.momentum]

def rawNormalized (z : ℝ × Params) := normalize z.1 (z.2.1.2+z.1^2*z.2.2.2)
  (rawEndpoint z.1 z.2.1.1 z.2.1.2 z.2.2.1)
def predicted (z : ℝ × Params) := endpoint z.1 (normalize z.1 z.2.1.2 z.2.1.1)

private theorem quadJet (x v j : ℝ) : Jet2 (quad x v j) x v (2*j) := by
  convert ((Jet2.const x).add (Jet2.time.mul (Jet2.const v))).add
    (Jet2.time.sq.mul (Jet2.const j)) using 1 <;> first | rfl | ring

private theorem raw_flat (p e : State) (beta r : ℝ) (ha : 0 < p .slope)
    (balance : p .sharpHess*p .confinement+p .slope*beta-p .slopeSpeed/p .slope = -p .tiltHess)
    (i : Fin 4) : Jet2 (fun t => rawNormalized (t,(p,beta),(e,r)) (measuredSlot i)-
      predicted (t,(p,beta),(e,r)) (measuredSlot i)) 0 0 0 := by
  let a := p .slope
  let b := p .confinement
  let l := p .logAmp
  let u := p .momentum/a
  let lam := p .sharpHess
  let f := drive b l
  let Q := Real.exp (2*l)
  have au : a*u=p .momentum := by dsimp [a,u]; field_simp [ha.ne']
  let z := fun t => rawEndpoint t p beta e
  have sm (i : Slot) : ContDiff ℝ ∞ (fun t => z t i) := by
    cases i <;> unfold z rawEndpoint quad <;> fun_prop
  have ja : Jet2 (fun t => z t .slope) a 0 (4*(p .slopeSpeed+a*lam*f)) := by
    convert quadJet a 0 (2*(p .slopeSpeed+a*lam*f)) using 1 <;> first | rfl | ring
  have jb : Jet2 (fun t => z t .confinement) b 0 (4*(p .confSpeed+a*beta*f)) := by
    convert quadJet b 0 (2*(p .confSpeed+a*beta*f)) using 1 <;> first | rfl | ring
  have jp : Jet2 (fun t => z t .momentum) (a*u) (2*a^2*f) (-2*a^3*Q*u) := by
    convert quadJet (p .momentum) (2*a^2*f) (-a^2*Q*p .momentum) using 1 <;>
      first | rfl | rw [←au]; ring
  have jl : Jet2 (fun t => z t .logAmp) l (2*a*u) (2*(a^2*f-a^2*u^2+2*p .cubic*Q+2*p .transverse)) := by
    convert quadJet l (2*p .momentum) (a^2*f-(p .momentum)^2+2*p .cubic*Q+2*p .transverse) using 1 <;>
      first | rfl | rw [←au]; ring
  have jn := quadJet (p .sharpHess) 0 (e .sharpHess)
  let V := fun t : ℝ => beta+t^2*r
  have jv : Jet2 V beta 0 (2*r) := by
    convert quadJet beta 0 r using 1
    funext t; simp [V,quad]
  obtain ⟨A,B,U⟩ := corrected_raw_jets (N:=fun t => z t .sharpHess) (V:=V) ha
    (sm _).contDiffAt (sm _).contDiffAt (sm _).contDiffAt (by unfold V; fun_prop)
    ja jb jp jn.val0 jv.val0 jn.first jv.first
  obtain ⟨a',b',l',u'⟩ := endpoint_jets p beta ha balance
  fin_cases i
  · convert A.sub a' using 1 <;> first | rfl | ring
  · convert B.sub b' using 1 <;> first | rfl | ring
  · convert jl.sub l' using 1 <;> first | rfl | ring
  · convert U.sub u' using 1 <;> first | rfl | ring

private theorem normalize_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {t v : X → ℝ} {p : X → State} (st : ContDiffOn ℝ ∞ t U)
    (sv : ContDiffOn ℝ ∞ v U) (sp : ContDiffOn ℝ ∞ p U) (hn : ∀ x∈U, p x .slope ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => normalize (t x) (v x) (p x)) U := by
  have ev (i : Slot) := (contDiffOn_pi.mp sp) i
  have su := (ev .momentum).div (ev .slope) hn
  have den (x) (hx : x ∈ U) : 2*p x .slope ≠ 0 := mul_ne_zero (by norm_num) (hn x hx)
  apply contDiffOn_pi.mpr
  intro i
  cases i <;> first | exact ev _ | exact (ev .slope).sub ((st.mul su).mul (ev .sharpHess)) | exact (ev .confinement).sub ((st.mul su).mul sv) | exact su.add (((st.mul (ev .sharpHess)).mul (su.pow 2)).div (contDiffOn_const.mul (ev .slope)) den)

/-- The four normalized output coordinates agree within Cδ³ on any compact
family of bounded phases and coefficients satisfying the metric identity.
The quadratic changes of higher slow fields may vary freely in that family. -/
theorem uniform_normalization {K : Set Params} (hk : IsCompact K)
    (pos : ∀ x ∈ K, 0 < x.1.1 .slope)
    (balance : ∀ x ∈ K, let p := x.1.1
      p .sharpHess*p .confinement+p .slope*x.1.2-p .slopeSpeed/p .slope = -p .tiltHess) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t x, 0 ≤ t → t ≤ 1/C → x ∈ K →
      ∀ i : Fin 4, |rawNormalized (t,x) (measuredSlot i)-predicted (t,x) (measuredSlot i)| ≤ C*t^3 := by
  let Z := ℝ × Params
  let p (z : Z) := z.2.1.1
  let g (z : Z) := rawEndpoint z.1 (p z) z.2.1.2 z.2.2.1
  have sg : ContDiff ℝ ∞ g := by
    apply contDiff_pi.mpr
    intro i
    cases i <;> unfold g p rawEndpoint quad drive <;> fun_prop
  let U := {z : Z | p z .slope ≠ 0 ∧ g z .slope ≠ 0}
  have op : IsOpen U := (isOpen_ne_fun (f:=fun z : Z => p z .slope) (by unfold p; fun_prop) (continuous_const (y:=(0:ℝ)))).inter
    (isOpen_ne_fun ((continuous_apply Slot.slope).comp sg.continuous) (continuous_const (y:=(0:ℝ))))
  have mem (x : Params) (hx : x ∈ K) : (0,x) ∈ U := ⟨(pos x hx).ne',by simpa [g,p,rawEndpoint,quad] using (pos x hx).ne'⟩
  have sn : ContDiffOn ℝ ∞ rawNormalized U := normalize_smooth contDiffOn_fst (by fun_prop) sg.contDiffOn (fun _ hz => hz.2)
  have s0 : ContDiffOn ℝ ∞ (fun z : Z => normalize z.1 z.2.1.2 (p z)) U := normalize_smooth contDiffOn_fst (by fun_prop) (by unfold p; fun_prop) (fun _ hz => hz.1)
  have se : ContDiff ℝ ∞ (fun y : ℝ × State => endpoint y.1 y.2) := by
    apply contDiff_pi.mpr
    intro i
    cases i <;> unfold endpoint quad drive <;> fun_prop
  have sy : ContDiffOn ℝ ∞ predicted U := se.comp_contDiffOn (contDiffOn_fst.prodMk s0)
  have individual (i : Fin 4) : ∃ C : ℝ, 1 ≤ C ∧ ∀ t x, 0 ≤ t → t ≤ 1/C → x ∈ K →
      |rawNormalized (t,x) (measuredSlot i)-predicted (t,x) (measuredSlot i)| ≤ C*t^3 := by
    let d (z : Z) := rawNormalized z (measuredSlot i)-predicted z (measuredSlot i)
    have sd : ContDiffOn ℝ ∞ d U := (contDiffOn_pi.mp sn _).sub (contDiffOn_pi.mp sy _)
    obtain ⟨C,hC,H⟩ := compact_flat op hk mem sd 3 (by
      intro x hx j hj
      have flat := raw_flat x.1.1 x.2.1 x.1.2 x.2.2 (pos x hx) (balance x hx) i
      interval_cases j
      · exact flat.val0
      · exact (timeJet_deriv op sd 0 0 x (mem x hx)).unique flat.first
      · have near : (fun t => timeJet 1 d (t,x)) =ᶠ[𝓝 0] deriv (fun t => d (t,x)) := by
          filter_upwards [(continuous_id.prodMk (continuous_const (y:=x))).continuousAt (op.mem_nhds (mem x hx))] with t ht
          exact (timeJet_deriv op sd 0 t x ht).deriv.symm
        exact ((timeJet_deriv op sd 1 0 x (mem x hx)).congr_of_eventuallyEq near.symm).unique flat.second)
    exact ⟨C,hC,fun t x ht hc hx => (H t x ht hc hx).2⟩
  choose C hC law using individual
  let L := ∑ i, C i
  have cap (i : Fin 4) : C i ≤ L := Finset.single_le_sum (fun j _ => (zero_le_one.trans (hC j))) (Finset.mem_univ _)
  refine ⟨L,(hC 0).trans (cap 0),?_⟩
  intro t x ht hl hx i
  exact (law i t x ht (hl.trans (one_div_le_one_div_of_le (zero_lt_one.trans_le (hC i)) (cap i))) hx).trans
    (mul_le_mul_of_nonneg_right (cap i) (pow_nonneg ht _))

#print axioms uniform_normalization
end EoS.R5.ConeMetric.Coordinates

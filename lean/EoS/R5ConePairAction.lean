module
public import EoS.R5ConeAction

/-! Uniform two-step corrected action with moving slope and confinement.
The quadratic endpoint contains the even pair terms after cancellation of the
odd force. The next step is to bound the deviation of the physical endpoint. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeAction.Pair
open R3.Action R4.Action Set Filter
open scoped ContDiff Topology

inductive Slot | slope | confinement | logAmp | momentum | sharpHess | tiltHess | cubic |
  confSpeed | transverse | slopeSpeed
  deriving DecidableEq, Fintype
abbrev State := Slot → ℝ

def phase (p : State) : CircleState := (p .confinement,p .logAmp,p .momentum)

def chi (G : CircleState → ℝ) (p : State) (v : CircleState) : ℝ :=
  ConeAction.correction G (p .slope) (p .sharpHess) (p .tiltHess) (p .cubic)
    (p .confSpeed) (p .transverse) v

def drift (p : State) := rate (p .slope) (p .sharpHess) (p .tiltHess) (p .cubic)
  (p .confinement) + p .slopeSpeed / p .slope

def quad (x v j t : ℝ) := x+t*v+t^2*j

def endpoint (t : ℝ) (p : State) : State :=
  let a := p .slope
  let b := p .confinement
  let l := p .logAmp
  let u := p .momentum
  let f := drive b l
  let Q := Real.exp (2*l)
  fun i => match i with
    | .slope => quad a 0 (2*p .slopeSpeed) t
    | .confinement => quad b 0 (2*p .confSpeed) t
    | .logAmp => quad l (2*a*u) (a^2*f+(p .sharpHess-a^2)*u^2+2*p .cubic*Q+2*p .transverse) t
    | .momentum => quad u (2*a*f) (-(2*p .tiltHess+(p .sharpHess+a^2)*Q)*u) t
    | i => p i

private theorem quad_jet (x v j : ℝ) : Jet2 (quad x v j) x v (2*j) := by
  convert ((Jet2.const x).add (Jet2.time.mul (Jet2.const v))).add
    (Jet2.time.sq.mul (Jet2.const j)) using 1 <;> first | rfl | ring

theorem chi_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {p : X → State} {v : X → CircleState}
    {G : CircleState → ℝ} (sG : Taylor.Smooth G) (sp : ContDiffOn ℝ ∞ p U)
    (sv : ContDiffOn ℝ ∞ v U) (hv : MapsTo v U positiveCylinder) :
    ContDiffOn ℝ ∞ (fun x => chi G (p x) (v x)) U := by
  obtain ⟨_,sH,_,sC,_⟩ := physical_differentials
  have g : ContDiffOn ℝ ∞ (fun x => G (v x)) U := sG.comp sv hv
  have h : ContDiffOn ℝ ∞ (fun x => Hphase (v x)) U := sH.comp sv hv
  have c : ContDiffOn ℝ ∞ (fun x => Cphase (v x)) U := sC.comp sv hv
  have ev (i : Slot) : ContDiffOn ℝ ∞ (fun x => p x i) U :=
    (contDiff_apply ℝ (fun _ : Slot => ℝ) i).contDiffOn.comp sp (mapsTo_univ ..)
  have pr : ContDiffOn ℝ ∞ (fun x => primitive (p x .slope) (p x .sharpHess) (p x .cubic) (v x)) U := by
    dsimp only [primitive,drive]
    have sa := ev .slope
    have sl := ev .sharpHess
    have sc := ev .cubic
    fun_prop
  have rt : ContDiffOn ℝ ∞ (fun x => rate (p x .slope) (p x .sharpHess) (p x .tiltHess) (p x .cubic) (v x).1) U := by
    unfold rate; fun_prop
  exact ((((ev .confSpeed).mul c).add ((rt.div_const 2).mul g)).sub (h.mul pr)).add
    ((ev .transverse).mul (h.mul sv.snd.snd))

private theorem end_smooth : ContDiff ℝ ∞ (fun z : ℝ × State => endpoint z.1 z.2) := by
  apply contDiff_pi.mpr
  intro i
  cases i <;> unfold endpoint quad drive <;> fun_prop

private theorem phase_smooth : ContDiff ℝ ∞ phase := by unfold phase; fun_prop

def defect (G : CircleState → ℝ) (t : ℝ) (p : State) :=
  let q := endpoint t p
  q .slope * phaseArea (phase q) + t*chi G p (phase q) -
    Real.exp (2*drift p*t^2)*(p .slope*phaseArea (phase p)+t*chi G p (phase p))

/-- A single correction works uniformly on any compact set of slow coefficients
and phases, including the oscillator center. The pair changes both slope and
confinement at their specified slow rates. -/
theorem quadratic_pair : ∃ G : CircleState → ℝ, Taylor.Smooth G ∧ ∀ {K : Set State},
    IsCompact K → (∀ p ∈ K, 0 < p .slope ∧ 0 < p .confinement) →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t p, 0 ≤ t → t ≤ 1/C → p ∈ K →
      0 < endpoint t p .confinement ∧ |defect G t p| ≤ C*t^3 := by
  obtain ⟨G,sG,law⟩ := corrected_pair_jet
  refine ⟨G,sG,?_⟩
  intro K hk pos
  let U := {z : ℝ × State | 0 < z.2 .slope ∧ 0 < z.2 .confinement ∧ 0 < endpoint z.1 z.2 .confinement}
  have e (i : Slot) : Continuous (fun z : ℝ × State => z.2 i) := (continuous_apply i).comp continuous_snd
  have op : IsOpen U := (isOpen_lt (continuous_const (y:=0)) (e .slope)).inter
    ((isOpen_lt (continuous_const (y:=0)) (e .confinement)).inter
      (isOpen_lt continuous_const ((continuous_apply Slot.confinement).comp end_smooth.continuous)))
  have zero (p : State) (hp : p ∈ K) : (0,p) ∈ U := by
    obtain ⟨a,b⟩ := pos p hp
    exact ⟨a,b,by simpa [endpoint,quad] using b⟩
  let D (z : ℝ × State) := defect G z.1 z.2
  have v0 : MapsTo (fun z : ℝ × State => phase z.2) U positiveCylinder := fun _ h => h.2.1
  have v2 : MapsTo (fun z : ℝ × State => phase (endpoint z.1 z.2)) U positiveCylinder := fun _ h => h.2.2
  have s0 := (phase_smooth.comp contDiff_snd).contDiffOn (s:=U)
  have s2 := (phase_smooth.comp end_smooth).contDiffOn (s:=U)
  have a0 := physical_differentials.1.comp s0 v0
  have a2 := physical_differentials.1.comp s2 v2
  have c0 := chi_smooth sG contDiffOn_snd s0 v0
  have c2 := chi_smooth sG contDiffOn_snd s2 v2
  have srate : ContDiffOn ℝ ∞ (fun z : ℝ × State => drift z.2) U := by
    unfold drift rate
    have sd : ContDiffOn ℝ ∞ (fun z : ℝ × State => z.2 .slopeSpeed / z.2 .slope) U :=
      ContDiffOn.div (by fun_prop) (by fun_prop) (fun _ hz => hz.1.ne')
    fun_prop
  have es := ((contDiff_apply ℝ (fun _ : Slot => ℝ) Slot.slope).comp end_smooth).contDiffOn (s:=U)
  have sD : ContDiffOn ℝ ∞ D U := by
    dsimp only [Function.comp_def] at a0 a2 c0 c2 es
    dsimp only [D,defect]
    fun_prop
  obtain ⟨C,hC,H⟩ := compact_flat op hk zero sD 3 (by
    intro p hp j hj
    obtain ⟨ha,hb⟩ := pos p hp
    let q := fun t => endpoint t p
    have eq0 : q 0 = p := by funext i; cases i <;> simp [q,endpoint,quad]
    have sm : ContDiff ℝ ∞ q := end_smooth.comp (contDiff_id.prodMk contDiff_const)
    have jet := (law _ _ ha hb (p .sharpHess) (p .tiltHess) (p .cubic) (p .confSpeed)
      (p .transverse) (p .slopeSpeed)).2 (p .logAmp) (p .momentum)
      (fun t => q t .slope) (fun t => q t .confinement) (fun t => q t .logAmp) (fun t => q t .momentum)
      (phase_smooth.comp sm).contDiffAt (by convert quad_jet (p .slope) 0 (2*p .slopeSpeed) using 1 <;> first | rfl | ring)
      (by convert quad_jet (p .confinement) 0 (2*p .confSpeed) using 1 <;> first | rfl | ring)
      (quad_jet ..) (quad_jet ..)
    let I := p .slope * phaseArea (phase p)
    let J := chi G p (phase p)
    change Jet2 _ I J (4*drift p*I) at jet
    have gain := (((Jet2.const (2*drift p)).mul Jet2.time.sq).exp).mul
      ((Jet2.const I).add (Jet2.time.mul (Jet2.const J)))
    have flat : Jet2 (fun t => D (t,p)) 0 0 0 := by
      convert jet.sub gain using 1 <;> first | rfl | solve | simp | simp; ring
    have h0 := zero p hp
    interval_cases j
    · exact flat.val0
    · exact (timeJet_deriv op sD 0 0 p h0).unique flat.first
    · have near : (fun t => timeJet 1 D (t,p)) =ᶠ[𝓝 0] deriv (fun t => D (t,p)) := by
        filter_upwards [(continuous_id.prodMk (continuous_const (y:=p))).continuousAt (op.mem_nhds h0)] with t ht
        exact (timeJet_deriv op sD 0 t p ht).deriv.symm
      exact ((timeJet_deriv op sD 1 0 p h0).congr_of_eventuallyEq near.symm).unique flat.second)
  exact ⟨C,hC,fun t p ht hc hp => ⟨(H t p ht hc hp).1.2.2,(H t p ht hc hp).2⟩⟩

#print axioms quadratic_pair
end EoS.R5.ConeAction.Pair

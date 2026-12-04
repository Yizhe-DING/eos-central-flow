module
public import EoS.R5ConeRawPerturbation

/-! Choose the regular compact action box before the stepsize. At the zero
slice, all measured endpoints have the same positive slow parameters. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric.Coordinates
open R3.Action R4.Action ConeAction.Pair Set Filter Metric
open scoped ContDiff Topology

def positiveStates : Set State := {p | 0<p .slope ∧ 0<p .confinement}

private theorem positive_open : IsOpen positiveStates :=
  (isOpen_lt continuous_const (continuous_apply Slot.slope)).inter
    (isOpen_lt continuous_const (continuous_apply Slot.confinement))

/-- A compact regular set contains the image of a sufficiently short
one-parameter slab, even if the functions are only known to be continuous
at the zero slice. The finite family can include all the intermediate states. -/
theorem regular_envelope {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ × X → State)
    (cont : ∀ i x, x∈K → ContinuousAt (f i) (0,x))
    (pos : ∀ i x, x∈K → f i (0,x) ∈ positiveStates) :
    ∃ B : Set State, IsCompact B ∧ B ⊆ positiveStates ∧ ∃ μ : ℝ, 0<μ ∧
      ∀ t x, 0≤t → t≤μ → x∈K → ∀ i, f i (t,x) ∈ B := by
  let S := ⋃ i, (fun x => f i (0,x)) '' K
  have cs : IsCompact S := isCompact_iUnion fun i => hk.image_of_continuousOn (fun x hx =>
    ((cont i x hx).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
  have sub : S ⊆ positiveStates := by
    rintro z hz
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hz
    exact pos i x hx
  obtain ⟨r,hr,inc⟩ := cs.exists_cthickening_subset_open positive_open sub
  let B := cthickening r S
  let V := interior (⋂ i, (f i) ⁻¹' thickening r S)
  have mem (x : X) (hx : x ∈ K) : (0,x) ∈ V := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.iInter_mem.mpr
    intro i
    apply (cont i x hx) (isOpen_thickening.mem_nhds _)
    exact self_subset_thickening hr S (mem_iUnion_of_mem i (mem_image_of_mem _ hx))
  have prod : ({0} : Set ℝ) ×ˢ K ⊆ V := by rintro ⟨_,x⟩ ⟨rfl,hx⟩; exact mem x hx
  obtain ⟨u,v,uo,_,hu,hv,uv⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior prod
  obtain ⟨s,hs,ball⟩ := Metric.mem_nhds_iff.mp (uo.mem_nhds (hu (mem_singleton _)))
  refine ⟨B,cs.cthickening,inc,s/2,by positivity,?_⟩
  intro t x ht hts hx i
  have tu : t∈u := ball (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht]; linarith)
  exact thickening_subset_cthickening _ _ <| mem_iInter.mp (interior_subset (uv ⟨tu,hv hx⟩)) i

abbrev Family := Params × State × ℝ

def supplied (t : ℝ) (x : Family) : State :=
  rawEndpoint t x.1.1.1 x.1.1.2 x.1.2.1 + (t^3+t^2*x.2.2) • x.2.1

def betaEnd (t : ℝ) (x : Family) := x.1.1.2 + t^2*x.1.2.2

def startState (t : ℝ) (x : Family) := normalize t x.1.1.2 x.1.1.1
def endState (t : ℝ) (x : Family) := normalize t (betaEnd t x) (supplied t x)

private theorem normalized_cont {X : Type*} [TopologicalSpace X] {x : X}
    {t b : X → ℝ} {p : X → State} (h : ContinuousAt t x) (hb : ContinuousAt b x)
    (hp : ContinuousAt p x) (nz : p x .slope ≠ 0) :
    ContinuousAt (fun z => normalize (t z) (b z) (p z)) x := by
  have ev (i : Slot) := (continuous_apply i).continuousAt.comp hp
  have u := (ev .momentum).div (ev .slope) nz
  apply continuousAt_pi.mpr
  intro i
  cases i <;> first | exact ev _ | exact (ev .slope).sub ((h.mul u).mul (ev .sharpHess)) | exact (ev .confinement).sub ((h.mul u).mul hb) | exact u.add (((h.mul (ev .sharpHess)).mul (u.pow 2)).div (continuousAt_const.mul (ev .slope)) (mul_ne_zero (by norm_num) nz))

/-- A compact set of bounded raw inputs, including bounded residuals, suffices
for the pair law. The bound is uniform before and after the entrance layer. -/
theorem family_pair : ∃ G : CircleState → ℝ, Taylor.Smooth G ∧ ∀ {S : Set Family},
    IsCompact S → (∀ x∈S, x.1.1.1 ∈ positiveStates ∧ 0≤x.2.2 ∧ x.2.2≤1) →
    (∀ x∈S, let p:=x.1.1.1; p .sharpHess*p .confinement+p .slope*x.1.1.2-p .slopeSpeed/p .slope = -p .tiltHess) →
    ∃ C μ : ℝ, 1 ≤ C ∧ 0<μ ∧ ∀ t x, 0≤t → t≤μ → x∈S →
    |corrected G t (endState t x)-Real.exp (2*drift (startState t x)*t^2)*corrected G t (startState t x)| ≤ C*(t^3+t^2*x.2.2) := by
  obtain ⟨G,sG,law⟩ := raw_pair
  refine ⟨G,sG,?_⟩
  intro S hs pos bal
  let R (z : ℝ × Family) := rawEndpoint z.1 z.2.1.1.1 z.2.1.1.2 z.2.1.2.1
  let Q (z : ℝ × Family) := supplied z.1 z.2
  let I (z : ℝ × Family) := startState z.1 z.2
  let O (z : ℝ × Family) := endState z.1 z.2
  let E (z : ℝ × Family) := endpoint z.1 (I z)
  have rs : Continuous R := by apply continuous_pi; intro i; cases i <;> unfold R rawEndpoint quad drive <;> fun_prop
  have qs : Continuous Q := by
    change Continuous (fun z : ℝ × Family => R z + (z.1^3+z.1^2*z.2.2.2) • z.2.2.1)
    fun_prop
  have es : Continuous (fun z : ℝ × State => endpoint z.1 z.2) := by
    apply continuous_pi; intro i; cases i <;> unfold endpoint quad drive <;> fun_prop
  have rz (x : Family) : R (0,x)=x.1.1.1 := by funext i; cases i <;> simp [R,rawEndpoint,quad]
  have qz (x : Family) : Q (0,x)=x.1.1.1 := by simpa [Q,supplied] using rz x
  have iz (x : Family) : I (0,x) ∈ positiveStates ↔ x.1.1.1 ∈ positiveStates := by simp [positiveStates,I,startState,normalize]
  have oz (x : Family) : O (0,x)=I (0,x) := by
    change normalize 0 (betaEnd 0 x) (Q (0,x))=normalize 0 _ _
    rw [qz]; simp [betaEnd]
  have ez (x : Family) : E (0,x)=I (0,x) := by funext i; cases i <;> simp [E,endpoint,quad]
  let maps : Fin 5 → (ℝ × Family) → State := ![Q,R,I,O,E]
  obtain ⟨K,hk,safe,μ,hμ,slab⟩ := regular_envelope hs maps (by
    intro j x hx
    have hn := (pos x hx).1.1.ne'
    have si : ContinuousAt I (0,x) := normalized_cont continuousAt_fst (by fun_prop) (by fun_prop) hn
    have so : ContinuousAt O (0,x) := normalized_cont continuousAt_fst (by unfold betaEnd; fun_prop) qs.continuousAt (by change Q (0,x) .slope ≠ 0; rw [qz]; exact hn)
    fin_cases j <;> first | exact qs.continuousAt | exact rs.continuousAt | exact si | exact so | exact es.continuousAt.comp (continuousAt_fst.prodMk si)) (by
    intro j x hx
    have h := (pos x hx).1
    have i := (iz x).mpr h
    fin_cases j
    · change Q (0,x) ∈ positiveStates; rwa [qz]
    · change R (0,x) ∈ positiveStates; rwa [rz]
    · exact i
    · change O (0,x) ∈ positiveStates; rwa [oz]
    · change E (0,x) ∈ positiveStates; rwa [ez])
  obtain ⟨J,bnd⟩ := hs.exists_bound_of_continuousOn (f:=id) continuousOn_id
  let L := max 1 J
  have lpos : 0<L := zero_lt_one.trans_le (le_max_left ..)
  let M := 4*L
  have mpos : 0 ≤ M := by dsimp [M]; positivity
  have Sproj := hs.image (continuous_fst (X:=Params) (Y:=State × ℝ))
  obtain ⟨C,hC,H⟩ := law Sproj (by rintro _ ⟨x,hx,rfl⟩; exact (pos x hx).1.1)
    (by rintro _ ⟨x,hx,rfl⟩; exact bal x hx) hk safe M mpos
  refine ⟨C,min μ (min 1 (1/C)),hC,by positivity,?_⟩
  intro t x ht small hx
  obtain ⟨sμ,st⟩ := le_min_iff.mp small
  obtain ⟨t1,sc⟩ := le_min_iff.mp st
  obtain ⟨_,hθ,h1⟩ := pos x hx
  have cap : ‖x‖ ≤ L := (bnd _ hx).trans (le_max_right ..)
  have cp : ‖x.1.1.1‖ ≤ L := (le_max_left ..).trans ((le_max_left ..).trans ((le_max_left ..).trans cap))
  have ce : ‖x.1.2.1‖ ≤ L := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_left ..).trans cap))
  have cn : ‖x.2.1‖ ≤ L := (le_max_left ..).trans ((le_max_right ..).trans cap)
  have cv : |x.1.1.2| ≤ L := (le_max_right ..).trans ((le_max_left ..).trans ((le_max_left ..).trans cap))
  have cr : |x.1.2.2| ≤ L := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_left ..).trans cap))
  let w := t^3+t^2*x.2.2
  have wn : 0≤w := by dsimp [w]; positivity
  have le2 : w ≤ 2*t^2 := by dsimp [w]; nlinarith only [mul_le_mul_of_nonneg_left t1 (sq_nonneg t),mul_le_mul_of_nonneg_left h1 (sq_nonneg t)]
  have lm : L≤M := by dsimp [M]; linarith
  have bv : |betaEnd t x| ≤ M := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
    dsimp [M]
    have tt : t^2≤1 := by nlinarith only [mul_le_mul t1 t1 ht zero_le_one]
    nlinarith only [cv,mul_le_mul tt cr (abs_nonneg _) zero_le_one,lpos.le]
  have near : ‖Q (t,x)-R (t,x)‖ ≤ M*w := by
    change ‖R (t,x)+w • x.2.1-R (t,x)‖ ≤ _
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg wn,mul_comm]
    exact mul_le_mul_of_nonneg_right (cn.trans lm) wn
  have oth (j : Slot) (hS : j ≠ .slope) (hB : j ≠ .confinement) (hL : j ≠ .logAmp) (hP : j ≠ .momentum) :
      |Q (t,x) j-x.1.1.1 j| ≤ M*t^2 := by
    have eq : Q (t,x) j-x.1.1.1 j = t^2*x.1.2.1 j+w*x.2.1 j := by
      cases j <;> first | contradiction | dsimp [Q,supplied,rawEndpoint,quad,w]; ring
    rw [eq]; apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t),abs_of_nonneg wn]
    have ecap : |x.1.2.1 j|≤L := (norm_le_pi_norm ..).trans ce
    have ncap : |x.2.1 j|≤L := (norm_le_pi_norm ..).trans cn
    dsimp [M]
    nlinarith only [mul_le_mul_of_nonneg_left ecap (sq_nonneg t),mul_le_mul le2 ncap (abs_nonneg _) (by positivity),mul_nonneg lpos.le (sq_nonneg t)]
  have inK := slab t x ht sμ hx
  exact H t x.2.2 x.1 (Q (t,x)) ht sc hθ h1 (mem_image_of_mem _ hx) bv (inK 0) (inK 1) (inK 2) (inK 3) (inK 4)
    ((norm_le_pi_norm ..).trans (cp.trans lm)) ((norm_le_pi_norm ..).trans (cp.trans lm)) oth near

#print axioms regular_envelope
#print axioms family_pair
end EoS.R5.ConeMetric.Coordinates

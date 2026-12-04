module

public import EoS.R5FlatSharpStep
public import EoS.R5FlatProjector
public import EoS.R5FlatGraph

/- The original Euclidean GD map in a fixed scalar normal coordinate.
   The sign of D.v is unconstrained on the valley. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Flat.ScalarGraph
open Set Filter
open scoped ContDiff Topology
variable {m q : ℕ}

def axis : Vec 1 := EuclideanSpace.single 0 1

private theorem axis_norm : ‖axis‖ = 1 := by simp [axis]

theorem normal_coordinate (w : Vec 1) : w = w 0 • axis := by
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i; simp [axis]

theorem signed_axis (D : Data m 0) (y : Vec m) (hy : y ∈ D.openSet) :
    D.v y = axis ∨ D.v y = -axis := by
  have h := D.unit y hy
  have c := normal_coordinate (D.v y)
  have hAbs : |(D.v y) 0| = 1 := calc
       |(D.v y) 0| = ‖(D.v y) 0 • axis‖ := by rw [norm_smul,axis_norm,Real.norm_eq_abs,mul_one]
       _ = 1 := c ▸ h
  rcases le_total 0 ((D.v y) 0) with hp | hm
  · rw [abs_of_nonneg hp] at hAbs; left; simpa [hAbs] using c
  · rw [abs_of_nonpos hm] at hAbs
    have hz : (D.v y) 0 = -1 := by linarith
    right; simpa [hz] using c

/-- Smoothness of the joint true map, including the step parameter, for all q. -/
theorem gd_smooth (D : Data m q) :
    ContDiff ℝ ∞ (fun p : ℝ × Pt m q => gd D p.1 p.2) := by
  let dY (p : ℝ × Pt m q) := fderiv ℝ (fun y => loss D p.1 (y,p.2.2)) p.2.1
  let dX (p : ℝ × Pt m q) := fderiv ℝ (fun x => loss D p.1 (p.2.1,x)) p.2.2
  have ly : ContDiff ℝ ∞ (fun z : (ℝ × Pt m q) × Vec m => loss D z.1.1 (z.2,z.1.2.2)) := by
    unfold loss
    have c : ContDiff ℝ ∞ (fun z : (ℝ × Pt m q) × Vec m => (z.2,z.1.2.2)) := contDiff_snd.prodMk contDiff_fst.snd.snd
    exact (D.smoothG.comp c).add (contDiff_fst.fst.mul (D.smoothH.comp c))
  have lx : ContDiff ℝ ∞ (fun z : (ℝ × Pt m q) × Vec (q+1) => loss D z.1.1 (z.1.2.1,z.2)) := by
    unfold loss
    have c : ContDiff ℝ ∞ (fun z : (ℝ × Pt m q) × Vec (q+1) => (z.1.2.1,z.2)) := contDiff_fst.snd.fst.prodMk contDiff_snd
    exact (D.smoothG.comp c).add (contDiff_fst.fst.mul (D.smoothH.comp c))
  have cy : ContDiff ℝ ∞ dY := ly.fderiv contDiff_snd.fst (by simp)
  have cx : ContDiff ℝ ∞ dX := lx.fderiv contDiff_snd.snd (by simp)
  unfold gd
  simp_rw [grad_riesz]
  exact (contDiff_snd.fst.sub ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.comp cy)).prodMk
    (contDiff_snd.snd.sub ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.comp cx))

theorem gd_base (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) : gd D 0 (y,0) = (y,0) := by
  have zero : (fun z => D.g (z,0)) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [D.isOpen.mem_nhds hy] with z hz using (D.flat z hz).1
  have tangent : grad (fun z => D.g (z,0)) y = 0 := by
    rw [grad_riesz,zero.fderiv_eq]; simp
  simp [gd,loss,tangent,(D.flat y hy).2]

def Y (D : Data m 0) (p : ℝ × Vec m × ℝ) := (gd D p.1 (p.2.1,p.2.2 • axis)).1
def X (D : Data m 0) (p : ℝ × Vec m × ℝ) := (gd D p.1 (p.2.1,p.2.2 • axis)).2 0
def drive (f : Pt m 0 → ℝ) (y : Vec m) (x : ℝ) := fderiv ℝ (fun w => f (y,w)) (x • axis) axis
def firstCenter (D : Data m 0) (y : Vec m) := -drive D.h y 0 / D.s y

private theorem maps_smooth (D : Data m 0) : ContDiff ℝ ∞ (Y D) ∧ ContDiff ℝ ∞ (X D) := by
  let C (p : ℝ × Vec m × ℝ) : ℝ × Pt m 0 := (p.1,p.2.1,p.2.2 • axis)
  have c : ContDiff ℝ ∞ C := contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_snd.snd.smul contDiff_const))
  have h := (gd_smooth D).comp c
  let coord : Vec 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  exact ⟨h.fst,coord.contDiff.comp h.snd⟩

private theorem drive_smooth {f : Pt m 0 → ℝ} (hf : ContDiff ℝ ∞ f) (y : Vec m) :
    ContDiff ℝ ∞ (drive f y) := by
  have sl : ContDiff ℝ ∞ (fun w => f (y,w)) := hf.comp (contDiff_const.prodMk contDiff_id)
  exact ((sl.fderiv_right (m:=∞) (by simp)).comp (contDiff_id.smul contDiff_const)).clm_apply contDiff_const

theorem scalar_step (D : Data m 0) (t : ℝ) (y : Vec m) (x : ℝ) :
    X D (t,y,x) = x - (drive D.g y x+t*drive D.h y x) := by
  have sg : ContDiff ℝ ∞ (fun w => D.g (y,w)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have sh : ContDiff ℝ ∞ (fun w => D.h (y,w)) := D.smoothH.comp (contDiff_const.prodMk contDiff_id)
  change (x • axis) 0 - fderiv ℝ (fun w => D.g (y,w)+t*D.h (y,w)) (x • axis) axis = _
  rw [fderiv_fun_add ((sg.differentiable (by simp)) _) (((sh.differentiable (by simp)) _).const_mul t),
    fderiv_const_mul ((sh.differentiable (by simp)) _) t]
  simp [axis,drive]

private theorem drive_deriv (D : Data m 0) (y : Vec m) (hy : y ∈ D.openSet) :
    HasDerivAt (drive D.g y) (D.s y) 0 := by
  let G := fun w => fderiv ℝ (fun v => D.g (y,v)) w axis
  have cc : ContDiff ℝ ∞ (fun v => D.g (y,v)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have sg : ContDiff ℝ ∞ G := (cc.fderiv_right (by simp)).clm_apply contDiff_const
  have ray : HasDerivAt (fun t : ℝ => t • axis) axis 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const axis
  have der := ((sg.differentiable (by simp)) ((0:ℝ) • axis)).hasFDerivAt.comp_hasDerivAt 0 ray
  have eig : Spectrum.hessian D y axis = D.s y • axis := by
    have ev := D.eig y hy
    rw [← Spectrum.hessian_eq] at ev
    rcases signed_axis D y hy with hp | hn
    · simpa [hp] using ev
    · simpa [hn] using ev
  have slope : fderiv ℝ G 0 axis = D.s y := by
    rw [← grad_pairing]
    change inner ℝ (normalBlock D.g y axis) axis = D.s y
    rw [← Spectrum.hessian_eq,eig,real_inner_smul_left,real_inner_self_eq_norm_sq,axis_norm]
    ring
  rw [zero_smul,slope] at der
  exact der

theorem multiplier_eq (D : Data m 0) (y : Vec m) (hy : y ∈ D.openSet) :
    Graph.multiplier (X D) y = 1-D.s y := by
  have line : HasDerivAt (fun x : ℝ => ((0,y,x):Graph.Domain (Vec m))) (0,0,1) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have der := (((maps_smooth D).2.differentiable (by simp)) (0,y,0)).hasFDerivAt.comp_hasDerivAt 0 line
  have dx : HasDerivAt (fun x : ℝ => X D (0,y,x)) (1-D.s y) 0 := by
    simpa only [scalar_step,zero_mul,add_zero,id_eq,Pi.sub_def] using (hasDerivAt_id (0:ℝ)).sub (drive_deriv D y hy)
  exact der.unique dx

private theorem maps_base (D : Data m 0) (y : Vec m) (hy : y ∈ D.openSet) :
    Y D (0,y,0) = y ∧ X D (0,y,0) = 0 := by
  simp [Y,X,gd_base D y hy]

/-- Every approximate invariant graph of at least second residual order has the
same first normal jet for the actual GD map. -/
theorem first_jet (D : Data m 0) (y : Vec m) (hy : y ∈ D.openSet)
    {B R : Graph.Phase (Vec m) → ℝ} (hB : ContDiff ℝ ∞ B) (hR : ContDiff ℝ ∞ R)
    (B0 : ∀ z, B (0,z)=0) (N : ℕ) (hN : 1 ≤ N)
    (fac : ∀ t, Graph.defect (Y D) (X D) B (t,y)=t^(N+1)*R (t,y)) :
    HasDerivAt (fun t : ℝ => B (t,y)) (firstCenter D y) 0 := by
  let L := Division.quotient B
  have hL : ContDiff ℝ ∞ L := Division.quotient_smooth hB
  have eqB (t : ℝ) (z : Vec m) : B (t,z) = t*L (t,z) := by
    simpa only [B0,sub_zero,smul_eq_mul] using Division.factor hB t z
  have hc : ContDiff ℝ ∞ (fun t : ℝ => (t,y)) := contDiff_id.prodMk contDiff_const
  have regB := hB.comp hc
  have dB : HasDerivAt (fun t : ℝ => B (t,y)) (L (0,y)) 0 := by
    have d := (hasDerivAt_id (0:ℝ)).mul (((hL.comp hc).differentiable (by simp)) 0).hasDerivAt
    simpa only [id_eq,one_mul,zero_mul,add_zero,Function.comp_def,Pi.mul_def,← eqB] using d
  let z (t : ℝ) := Y D (t,y,B (t,y))
  have zr : ContDiff ℝ ∞ z := (maps_smooth D).1.comp (contDiff_id.prodMk (contDiff_const.prodMk regB))
  have z0 : z 0 = y := by simp [z,B0,(maps_base D y hy).1]
  have zc : ContDiff ℝ ∞ (fun t : ℝ => (t,z t)) := contDiff_id.prodMk zr
  have dBZ : HasDerivAt (fun t : ℝ => B (t,z t)) (L (0,y)) 0 := by
    have d := (hasDerivAt_id (0:ℝ)).mul (((hL.comp zc).differentiable (by simp)) 0).hasDerivAt
    simpa only [id_eq,one_mul,zero_mul,add_zero,Function.comp_def,Pi.mul_def,← eqB,z0] using d
  have ds := ((B0 y).symm ▸ drive_deriv D y hy).comp 0 dB
  have dh := (hasDerivAt_id (0:ℝ)).mul ((((drive_smooth D.smoothH y).comp regB).differentiable (by simp)) 0).hasDerivAt
  have step : HasDerivAt (fun t : ℝ => Graph.defect (Y D) (X D) B (t,y))
      (L (0,y) - (D.s y * L (0,y) + drive D.h y 0) - L (0,y)) 0 := by
    simpa [Graph.defect,scalar_step,z,Function.comp_def,Pi.sub_def,Pi.add_def,Pi.mul_def,B0] using
      (dB.sub (ds.add dh)).sub dBZ
  have dp := (hasDerivAt_id (0:ℝ)).pow (N+1)
  have dn : HasDerivAt (fun t : ℝ => Graph.defect (Y D) (X D) B (t,y)) 0 0 := by
    have d := dp.mul (((hR.comp hc).differentiable (by simp)) 0).hasDerivAt
    simpa [fac,Function.comp_def,Pi.mul_def,zero_pow (by omega : N ≠ 0)] using d
  have cancel := step.unique dn
  have spos : 0 < D.s y := by linarith [D.top_sep y hy,D.gap_le_one]
  have val : L (0,y) = firstCenter D y := by
    unfold firstCenter; apply (eq_div_iff spos.ne').mpr; linarith only [cancel,mul_comm (D.s y) (L (0,y))]
  rwa [← val]

/-- Arbitrary-order graphs for the frozen Euclidean GD map when q=0. Each
positive order also has a smooth second remainder relative to its first center. -/
theorem actual_graph (D : Data m 0) (y₀ : Vec m) (inside : y₀ ∈ D.openSet) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball y₀ r ⊆ D.openSet ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ B R S : Graph.Phase (Vec m) → ℝ, ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ S ∧
      (∀ y, B (0,y)=0) ∧ ∀ y ∈ Metric.ball y₀ r,
        HasDerivAt (fun t : ℝ => B (t,y)) (firstCenter D y) 0 ∧
        ∀ t, Graph.defect (Y D) (X D) B (t,y) = t^(N+1)*R (t,y) ∧
          B (t,y) - t*firstCenter D y = t^2*S (t,y) := by
  obtain ⟨r,hr,subU,all⟩ := Graph.local_arbitrary_order_graph (maps_smooth D).1 (maps_smooth D).2 D.isOpen
    (fun y hy => (maps_base D y hy).1) (fun y hy => (maps_base D y hy).2)
    (fun y hy => by rw [multiplier_eq D y hy]; linarith [D.top_sep y hy,D.gap_le_one]) y₀ inside
  refine ⟨r,hr,subU,?_⟩
  intro N hN
  obtain ⟨B,R,hB,hR,B0,fac⟩ := all N
  refine ⟨B,R,Division.remainder B 2,hB,hR,Division.remainder_smooth hB 2,B0,?_⟩
  intro y hy
  have dB := first_jet D y (subU hy) hB hR B0 N hN (fun t => fac t y hy)
  refine ⟨dB,?_⟩
  intro t
  refine ⟨fac t y hy,?_⟩
  have line := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) y)
  have d := (((hB.differentiable (by simp)) (0,y)).hasFDerivAt.comp_hasDerivAt 0 line).unique dB
  have coef : Division.remainder B 1 (0,y) = firstCenter D y := (Division.quotient_zero B y).trans d
  have tay := Division.finite_factor hB 2 t y
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,coef] at tay
  change _ = _ + _ + _ + _ at tay
  change B (t,y) = 0 + t^0 • B (0,y) + t^1 • firstCenter D y + t^2 • Division.remainder B 2 (t,y) at tay
  simp only [B0,zero_add,pow_one,smul_eq_mul] at tay
  linarith only [tay]

/-- Uniform ambient vector defect and centering bounds on compact sets in the
chart. Both indices in the defect use the base coordinate updated by actual GD. -/
theorem compact_graph_bounds (D : Data m 0) (y₀ : Vec m) (inside : y₀ ∈ D.openSet) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball y₀ r ⊆ D.openSet ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ B : Graph.Phase (Vec m) → ℝ, ContDiff ℝ ∞ B ∧ (∀ y, B (0,y)=0) ∧
      ∀ K : Set (Graph.Phase (Vec m)), IsCompact K → (∀ p ∈ K, p.2 ∈ Metric.ball y₀ r) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K,
        let out := gd D p.1 (p.2,B p • axis)
        ‖out.2 - B (p.1,out.1) • axis‖ ≤ C*|p.1|^(N+1) ∧
        |B p - p.1*firstCenter D p.2| ≤ C*|p.1|^2 := by
  obtain ⟨r,hr,subU,all⟩ := actual_graph D y₀ inside
  refine ⟨r,hr,subU,?_⟩
  intro N hN
  obtain ⟨B,R,S,hB,hR,hS,B0,fac⟩ := all N hN
  refine ⟨B,hB,B0,?_⟩
  intro K hK loc
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hR.continuous.continuousOn
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hS.continuous.continuousOn
  let M := max (max A C) 0
  refine ⟨M,le_max_right _ _,?_⟩
  intro p hp
  let t := p.1
  let y := p.2
  have pair := (fac y (loc p hp)).2 t
  let out := gd D t (y,B (t,y) • axis)
  have coord : out.2 - B (t,out.1) • axis = Graph.defect (Y D) (X D) B (t,y) • axis := by
    change out.2 - B (t,out.1) • axis = (out.2 0 - B (t,out.1)) • axis
    rw [sub_smul,← normal_coordinate out.2]
  have ra : |R (t,y)| ≤ M := (hA _ hp).trans ((le_max_left A C).trans (le_max_left (max A C) 0))
  have sc : |S (t,y)| ≤ M := (hC _ hp).trans ((le_max_right A C).trans (le_max_left (max A C) 0))
  change ‖out.2 - B (t,out.1) • axis‖ ≤ M*|t|^(N+1) ∧ _
  rw [coord,norm_smul,axis_norm,mul_one,Real.norm_eq_abs,pair.1,abs_mul,abs_pow]
  constructor
  · rw [mul_comm M]; exact mul_le_mul_of_nonneg_left ra (by positivity)
  · change |B (t,y) - t*firstCenter D y| ≤ M*|t|^2
    rw [pair.2,abs_mul,abs_pow,mul_comm M]
    exact mul_le_mul_of_nonneg_left sc (by positivity)

#print axioms gd_smooth
#print axioms signed_axis
#print axioms multiplier_eq
#print axioms first_jet
#print axioms actual_graph
#print axioms compact_graph_bounds

end EoS.R5.Flat.ScalarGraph

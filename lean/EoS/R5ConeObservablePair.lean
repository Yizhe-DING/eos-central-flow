module
public import EoS.R5FlatSharpIncrement

/-! Read any smooth slow observable at a perturbed two-step basepoint.
The allowed physical displacement defect is cubic. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric.Fields
open Flat (Vec)
open Set Filter R4.Action
open scoped ContDiff Topology
variable {m : ℕ}

theorem observable_taylor (f : Vec m → ℝ) {U K : Set (Vec m)} (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hk : IsCompact K) (hopen : K ⊆ U) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t y v, 0 ≤ t → t ≤ 1/C → y ∈ K → ‖v‖ ≤ B →
      y+t • v ∈ U ∧ |f (y+t • v)-f y-t*fderiv ℝ f y v| ≤ C*t^2 := by
  let base (z : ℝ × (Vec m × Vec m)) := z.2.1
  let shifted (z : ℝ × (Vec m × Vec m)) := z.2.1+z.1 • z.2.2
  let V := (base ⁻¹' U) ∩ (shifted ⁻¹' U)
  let r (z : ℝ × (Vec m × Vec m)) :=
    f (shifted z)-f (base z)-z.1*fderiv ℝ f (base z) z.2.2
  have sm0 : ContDiff ℝ ∞ base := contDiff_snd.fst
  have sm1 : ContDiff ℝ ∞ shifted := by unfold shifted; fun_prop
  have Uo : IsOpen V := (op.preimage sm0.continuous).inter (op.preimage sm1.continuous)
  have m0 : MapsTo base V U := fun _ hz => hz.1
  have m1 : MapsTo shifted V U := fun _ hz => hz.2
  have sm : ContDiffOn ℝ ∞ r V := by
    have d := hf.fderiv_of_isOpen op (by simp : (∞ : WithTop ℕ∞)+1 ≤ ∞)
    exact ((hf.comp sm1.contDiffOn m1).sub
        (hf.comp sm0.contDiffOn m0)).sub
      (contDiffOn_fst.mul ((d.comp sm0.contDiffOn m0).clm_apply contDiffOn_snd.snd))
  let N := Metric.closedBall (0 : Vec m) B
  have mem {p : Vec m × Vec m} (hp : p ∈ K ×ˢ N) : ((0:ℝ),p) ∈ V :=
    ⟨hopen hp.1,by simpa [shifted] using hopen hp.1⟩
  obtain ⟨C,hC,bd⟩ := compact_flat (g := r) Uo (hk.prod (isCompact_closedBall _ B))
    (fun _ hp => mem hp) sm 2 (by
      rintro ⟨y,v⟩ hp j hj
      interval_cases j
      · simp [timeJet,r,shifted,base]
      · apply (timeJet_deriv Uo sm 0 0 (y,v) (mem hp)).unique
        have path := (hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id 0).smul_const v)
        have hpath : HasDerivAt (fun t : ℝ => y+t • v) v 0 := by simpa [Pi.add_def] using path
        have dh := (hf.contDiffAt (op.mem_nhds (hopen hp.1))).differentiableAt (by simp)
        have ds : HasDerivAt (fun t : ℝ => f (y+t • v)) (fderiv ℝ f y v) 0 := by
          have dz : DifferentiableAt ℝ f (y+(0:ℝ) • v) := by simpa using dh
          simpa [Function.comp_def] using dz.hasFDerivAt.comp_hasDerivAt 0 hpath
        have H := (ds.sub_const (f y)).sub ((hasDerivAt_id 0).mul_const (fderiv ℝ f y v))
        simpa [timeJet,r,shifted,base,Pi.sub_def] using H)
  refine ⟨C,hC,?_⟩
  intro t y v ht hsmall hy hv
  obtain ⟨inU,bound⟩ := bd t (y,v) ht hsmall ⟨hy,by simpa [Metric.mem_closedBall] using hv⟩
  exact ⟨inU.2,bound⟩

/-- A cubic perturbation of a quadratic displacement changes every smooth
base observable by its differential applied to the nominal displacement,
up to a uniform cubic remainder on the initial compact set. -/
theorem observable_pair (f : Vec m → ℝ) {U K : Set (Vec m)} (op : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hk : IsCompact K) (sub : K ⊆ U) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ t y z v, 0<t → t≤μ → y∈K → ‖v‖ ≤ M →
      ‖z-y-t^2 • v‖ ≤ M*t^3 → z∈U ∧ |f z-f y-t^2*fderiv ℝ f y v| ≤ C*t^3 := by
  obtain ⟨B,hB,law⟩ := observable_taylor f op hf hk sub (2*M)
  obtain ⟨J,bnd⟩ := hk.exists_bound_of_continuousOn
    ((hf.fderiv_of_isOpen op (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).continuousOn.mono sub)
  let L := max 1 J
  have hL : 0<L := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨B+L*M,min 1 (1/B),by positivity,by positivity,?_⟩
  intro t y z v ht hsmall hy hv err
  obtain ⟨t1,ts⟩ := le_min_iff.mp hsmall
  let w := (t^2)⁻¹ • (z-y)
  have wmul : t^2 • w=z-y := by simp [w,smul_smul,ht.ne']
  have wz : y+t^2 • w=z := by rw [wmul]; abel
  have hdiff : t^2 * ‖w-v‖ ≤ M*t^3 := by
    rw [← Real.norm_of_nonneg (sq_nonneg t),← norm_smul,smul_sub,wmul]; exact err
  have diff : ‖w-v‖ ≤ M*t := by
    apply le_of_mul_le_mul_left (a:=t^2) _ (sq_pos_of_pos ht)
    exact hdiff.trans_eq (by ring)
  have wb : ‖w‖ ≤ 2*M := by
    have H := norm_add_le (w-v) v
    rw [sub_add_cancel] at H
    linarith [mul_le_mul_of_nonneg_left t1 hM]
  have tt : t^2 ≤ t := by nlinarith only [mul_le_mul_of_nonneg_left t1 ht.le]
  obtain ⟨hz,rem⟩ := law (t^2) y w (sq_nonneg _) (tt.trans ts) hy wb
  rw [wz] at hz rem
  let df := fderiv ℝ f y
  have bd := (df.le_opNorm (w-v)).trans (mul_le_mul ((bnd _ hy).trans (le_max_right ..)) diff
    (norm_nonneg _) hL.le)
  rw [map_sub,Real.norm_eq_abs] at bd
  refine ⟨hz,?_⟩
  rw [show f z-f y-t^2*df v=(f z-f y-t^2*df w)+t^2*(df w-df v) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
  apply (add_le_add rem (mul_le_mul_of_nonneg_left bd (sq_nonneg t))).trans
  nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t1 (pow_nonneg ht.le 3)) (by linarith : 0 ≤ B)]

#print axioms observable_pair
end EoS.R5.ConeMetric.Fields

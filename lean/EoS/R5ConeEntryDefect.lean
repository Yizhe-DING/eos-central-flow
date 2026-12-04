module
public import EoS.R5ConeActualNormal
public import EoS.R5ConeGraphMotion

/- Target: derive the cubic moving-graph defect from actual cone steps, then
propagate the true stable displacement across the entry layer. Progress:
square-amplitude transport and the spectral recurrence on a controlled tube.
Next: use the result in the paired action expansion. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Slaving
open Flat (Vec Pt)
open Set
open scoped ContDiff
variable {m q : ℕ}

private theorem top_pair (D : Flat.Data m q) (y : Vec m) (hy : y ∈ D.openSet) (u : Vec (q+1)) :
    inner ℝ (D.v y) (Flat.Spectrum.hessian D y u) = D.s y * inner ℝ (D.v y) u := by
  let H := Flat.Spectrum.hessian D y
  have sm : ContDiff ℝ ∞ (fun z => D.g (y,z)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have sym : inner ℝ (H u) (D.v y) = inner ℝ (H (D.v y)) u := by
    rw [Flat.Spectrum.hessian_inner,Flat.Spectrum.hessian_inner]
    exact sm.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  rw [real_inner_comm (H u) (D.v y),sym,Flat.Spectrum.hessian_eq,D.eig y hy,real_inner_smul_left]

private theorem at_unit {n : ℕ} {u : Vec n} (hu : ‖u‖=1) (v : Vec n) :
    |inner ℝ u v| ≤ ‖v‖ := by simpa [hu] using abs_real_inner_le_norm u v

private theorem top_square (D : Flat.Data m q) (y : Vec m) (u : Vec (q+1)) :
    (inner ℝ (D.v y) u)^2 = inner ℝ u (Flat.Spectrum.topProjector D y u) := by
  rw [Flat.Spectrum.topProjector_apply,real_inner_smul_right,real_inner_comm u (D.v y),pow_two]

/-- At the next footpoint x² changes by at most O(δ³). This holds for
independently selected orientations of the two eigenlines. -/
theorem square_step {mode : FiberBound} (D : Cone.Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ y ξ, 0 < δ → δ ≤ μ → y ∈ S →
      ‖ξ‖ ≤ A*δ → ‖Flat.perp D.flat y ξ‖ ≤ A*δ^2 → |D.flat.s y-2| ≤ A*δ →
      let z := step D (δ^2) (y,ξ)
      let x := inner ℝ (D.flat.v y) ξ
      let x' := inner ℝ (D.flat.v z.1) z.2
      z.1 ∈ S → ‖z.2‖ ≤ A*δ → |x'^2-x^2| ≤ C*δ^3 := by
  obtain ⟨L,μ,hL,hμ,expansion⟩ := actual_expansion D adm hs sub hA
  obtain ⟨J,_,_,_,lip⟩ := Flat.Covariance.coefficient_bounds D.flat hs sub
  obtain ⟨N,hN⟩ := hs.bddAbove_image (((cubicVector_smooth D.flat).continuousOn.mono sub).norm)
  obtain ⟨M,hM⟩ := hs.bddAbove_image (drive_gradient_smooth D.flat).continuous.norm.continuousOn
  let V := max 1 (max N M)
  have hV : 0 < V := zero_lt_one.trans_le (le_max_left ..)
  let F := (1+A^2)*V
  let G := A^2+F+L
  have hF : 0 < F := by dsimp [F]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨1+2*G*A+(J:ℝ)*L*A^2,min 1 μ,by positivity,lt_min one_pos hμ,?_⟩
  intro δ y ξ hd ht hy hx hw sharp
  dsimp only
  intro hz hnext
  let z := step D (δ^2) (y,ξ)
  let v := D.flat.v y
  let x := inner ℝ v ξ
  let b := inner ℝ v z.2
  let c := inner ℝ (D.flat.v z.1) z.2
  let H := Flat.Spectrum.hessian D.flat y
  let f := (x^2/2) • Flat.cubicVector D.flat y + δ^2 • Flat.VectorCenter.normalGrad D.flat.h (y,0)
  let R := z.2-(ξ-H ξ-f)
  obtain ⟨d1,small⟩ := le_min_iff.mp ht
  obtain ⟨dy,nr⟩ := expansion δ y ξ hd small hy hx hw
  change ‖z.1-y‖ ≤ _ at dy
  change ‖R‖ ≤ _ at nr
  have unit := D.flat.unit y (sub hy)
  have xbound : |x| ≤ A*δ := (at_unit unit ξ).trans hx
  have bbound : |b| ≤ A*δ := (at_unit unit z.2).trans hnext
  have x2 : x^2 ≤ A^2*δ^2 := by simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg x) xbound 2
  have c1 : ‖Flat.cubicVector D.flat y‖ ≤ V :=
    (hN (mem_image_of_mem _ hy)).trans ((le_max_left ..).trans (le_max_right ..))
  have c2 : ‖Flat.VectorCenter.normalGrad D.flat.h (y,0)‖ ≤ V :=
    (hM (mem_image_of_mem _ hy)).trans ((le_max_right ..).trans (le_max_right ..))
  have nf : ‖f‖ ≤ F*δ^2 := by
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ x^2/2),
      abs_of_nonneg (sq_nonneg δ)]
    dsimp [F]
    nlinarith only [mul_le_mul_of_nonneg_left c1 (show 0≤x^2/2 by positivity),
      mul_le_mul_of_nonneg_left c2 (sq_nonneg δ),mul_le_mul_of_nonneg_right x2 hV.le,
      mul_nonneg (sq_nonneg x) hV.le]
  have zrep : z.2 = (ξ-H ξ-f)+R := by dsimp [R]; abel
  have xt : inner ℝ v (H ξ) = D.flat.s y*x := top_pair D.flat y (sub hy) ξ
  have br : b+x = (2-D.flat.s y)*x - inner ℝ v f + inner ℝ v R := by
    dsimp only [b]
    rw [zrep,inner_add_right,inner_sub_right,inner_sub_right,xt]
    change x-_-_+_+x=_
    ring
  have plus : |b+x| ≤ G*δ^2 := by
    rw [br]
    apply (abs_add_le ..).trans
    apply (add_le_add (abs_sub ..) le_rfl).trans
    rw [abs_mul,abs_sub_comm 2]
    have s := mul_le_mul sharp xbound (abs_nonneg _) (mul_nonneg hA hd.le)
    have f0 := (at_unit unit f).trans nf
    have r0 := (at_unit unit R).trans nr
    dsimp only [G]
    nlinarith only [s,f0,r0,mul_nonneg (mul_nonneg hL.le (sq_nonneg δ)) (sub_nonneg.mpr d1)]
  have minus : |b-x| ≤ 2*A*δ := (abs_sub ..).trans (by linarith only [bbound,xbound])
  have change_b : |b^2-x^2| ≤ (2*G*A)*δ^3 := by
    rw [show b^2-x^2=(b+x)*(b-x) by ring,abs_mul]
    nlinarith only [mul_le_mul plus minus (abs_nonneg _) (mul_nonneg hG.le (sq_nonneg δ))]
  let T := Flat.Spectrum.topProjector D.flat
  have rot : c^2-b^2 = inner ℝ z.2 ((T z.1-T y) z.2) := by
    change (inner ℝ _ _)^2-(inner ℝ _ _)^2 = _
    rw [top_square,top_square,sub_apply,inner_sub_right]
  have op := (lip.norm_sub_le hz hy).trans (mul_le_mul_of_nonneg_left dy J.coe_nonneg)
  have nr' : ‖(T z.1-T y) z.2‖ ≤ ((J:ℝ)*(L*δ^2))*(A*δ) :=
    ((T z.1-T y).le_opNorm _).trans (mul_le_mul op hnext (norm_nonneg _) (by positivity))
  have change_c : |c^2-b^2| ≤ ((J:ℝ)*L*A^2)*δ^3 := by
    rw [rot]
    apply (abs_real_inner_le_norm ..).trans
    apply (mul_le_mul hnext nr' (norm_nonneg _) (by positivity)).trans
    nlinarith only [mul_le_mul_of_nonneg_right d1 (show 0≤(J:ℝ)*L*A^2*δ^3 by positivity)]
  change |c^2-x^2| ≤ _
  rw [show c^2-x^2=(c^2-b^2)+(b^2-x^2) by ring]
  exact (abs_add_le ..).trans (by nlinarith only [change_b,change_c,pow_nonneg hd.le 3])

def error (D : Cone.Data m q) (ε : ℝ) (z : Pt m q) :=
  Flat.perp D.flat z.1 z.2 - graph D.flat ε (inner ℝ (D.flat.v z.1) z.2) z.1

/-- The order-two graph is invariant up to a cubic local error under the
actual cone step, with the old and new stable spaces in the same fixed
normal coordinates. -/
theorem graph_defect {mode : FiberBound} (D : Cone.Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ y ξ, 0 < δ → δ ≤ μ → y ∈ S →
      ‖ξ‖ ≤ A*δ → ‖Flat.perp D.flat y ξ‖ ≤ A*δ^2 → |D.flat.s y-2| ≤ A*δ →
      let z := step D (δ^2) (y,ξ)
      z.1 ∈ S → ‖z.2‖ ≤ A*δ →
      ‖error D (δ^2) z - linear D.flat y (error D (δ^2) (y,ξ))‖ ≤ C*δ^3 := by
  obtain ⟨L,μ,hL,hμ,expansion⟩ := actual_expansion D adm hs sub hA
  obtain ⟨J,c,hJ,hc,affine⟩ := affine_stable_step D adm hs sub hA
  obtain ⟨N,b,hN,hb,flip⟩ := square_step D adm hs sub hA
  obtain ⟨G,hG,move⟩ := graph_motion D.flat hs sub
  refine ⟨J+G*(N+(1+A^2)*L),min 1 (min μ (min c b)),by positivity,by positivity,?_⟩
  intro δ y ξ hd ht hy hx hw sharp
  dsimp only
  intro hz hnext
  let z := step D (δ^2) (y,ξ)
  let x := inner ℝ (D.flat.v y) ξ
  let x' := inner ℝ (D.flat.v z.1) z.2
  obtain ⟨d1,du,dc,db⟩ := le_min_iff.mp ht |>.imp_right le_min_iff.mp |>.imp_right (And.imp_right le_min_iff.mp)
  have dy := (expansion δ y ξ hd du hy hx hw).1
  have aff := affine δ y ξ hd dc hy hx hw hz hnext
  have flip' := flip δ y ξ hd db hy hx hw sharp hz hnext
  have unit := D.flat.unit y (sub hy)
  have xb : |x| ≤ A*δ := (at_unit unit ξ).trans hx
  have x2 : x^2 ≤ A^2*δ^2 := by simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg x) xb 2
  have motion := move y hy z.1 hz x x' (δ^2) (sq_nonneg _)
  have sf : δ^2+x^2 ≤ (1+A^2)*δ^2 := by nlinarith only [x2]
  have dy' := mul_le_mul sf dy (norm_nonneg _) (by positivity)
  have graphstep : ‖graph D.flat (δ^2) x' z.1-graph D.flat (δ^2) x y‖ ≤
      G*(N+(1+A^2)*L)*δ^3 := by
    apply motion.trans
    have d4 : (1+A^2)*L*δ^4 ≤ (1+A^2)*L*δ^3 := by
      nlinarith only [mul_le_mul_of_nonneg_right d1 (show 0≤(1+A^2)*L*δ^3 by positivity)]
    apply (mul_le_mul_of_nonneg_left (add_le_add flip' dy') hG.le).trans
    nlinarith only [mul_le_mul_of_nonneg_left d4 hG.le]
  let w := Flat.perp D.flat y ξ
  let w' := Flat.perp D.flat z.1 z.2
  let g := graph D.flat (δ^2) x y
  let g' := graph D.flat (δ^2) x' z.1
  let Aop := linear D.flat y
  let f := force D.flat (δ^2) x y
  have fx : Aop g-f=g := graph_fixed D.flat _ _ _ (sub hy)
  have eqn : (w'-g')-Aop (w-g) = (w'-(Aop w-f))+(g-g') := by
    rw [map_sub,show Aop g=g+f from sub_eq_iff_eq_add.mp fx]; abel
  change ‖(w'-g')-Aop (w-g)‖ ≤ _
  rw [eqn]
  have gg : ‖g-g'‖ ≤ G*(N+(1+A^2)*L)*δ^3 := by rw [norm_sub_rev]; exact graphstep
  exact (norm_add_le _ _).trans ((add_le_add aff gg).trans (by ring_nf; exact le_rfl))

#print axioms square_step
#print axioms graph_defect
end EoS.R5.Cone.Slaving

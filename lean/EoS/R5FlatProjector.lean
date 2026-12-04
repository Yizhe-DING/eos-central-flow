module

public import EoS.R5FlatSpectrum
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/- Target: smooth local gauges and sign-independent spectral projections
   for the actual simple top eigenline of the frozen W⁺ data. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Spectrum
open Filter Set
open scoped ContDiff Topology
variable {m q : ℕ}

private theorem smooth_hessian (D : Data m q) : ContDiff ℝ ∞ (hessian D) := by
  let G (p : Pt m q) := fderiv ℝ (fun x => D.g (p.1,x)) p.2
  have smG : ContDiff ℝ ∞ G := by
    apply ContDiff.fderiv (m:=∞) (n:=∞) (f:=fun (p : Pt m q) x => D.g (p.1,x))
      (g:=Prod.snd) _ contDiff_snd (by simp)
    exact D.smoothG.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  have smH : ContDiff ℝ ∞ (fun y : Vec m => fderiv ℝ (fun x => G (y,x)) 0) := by
    apply ContDiff.fderiv (m:=∞) (n:=∞) smG contDiff_const (by simp)
  unfold hessian
  exact contDiff_const.clm_comp smH

private def pencil (D : Data m q) (e : Vec (q+1)) (y : Vec m) :=
  D.s y • ContinuousLinearMap.id ℝ (Vec (q+1)) - hessian D y +
    InnerProductSpace.rankOne ℝ e e

private theorem pencil_apply (D : Data m q) (e : Vec (q+1)) (y : Vec m) (w : Vec (q+1)) :
    pencil D e y w = D.s y • w - hessian D y w + inner ℝ e w • e := rfl

private theorem adjoint_eigen (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) (w : Vec (q+1)) :
    inner ℝ (hessian D y w) (D.v y) = D.s y * inner ℝ (D.v y) w := by
  let f := fun x => D.g (y,x)
  have sm : ContDiff ℝ ∞ f := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have sym : inner ℝ (hessian D y w) (D.v y) = inner ℝ (hessian D y (D.v y)) w := by
    rw [hessian_inner,hessian_inner]
    exact sm.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  rw [sym,hessian_eq,D.eig y hy,real_inner_smul_left]

private theorem pencil_base (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    (pencil D (D.v y) y).IsInvertible := by
  let A := pencil D (D.v y) y
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro w hw
    have hu : inner ℝ (D.v y) (D.v y) = 1 := by rw [real_inner_self_eq_norm_sq,D.unit y hy]; norm_num
    have ht := congrArg (fun z => inner ℝ z (D.v y)) hw
    change inner ℝ (pencil D (D.v y) y w) (D.v y) = _ at ht
    rw [pencil_apply,inner_add_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,hu,
      adjoint_eigen D y hy w,real_inner_comm w (D.v y),inner_zero_left] at ht
    have orth : inner ℝ (D.v y) w = 0 := by
      rw [real_inner_comm]; linarith only [ht]
    have hw' : hessian D y w = D.s y • w := by
      change pencil D (D.v y) y w = 0 at hw
      rw [pencil_apply,orth,zero_smul,add_zero,sub_eq_zero] at hw
      exact hw.symm
    by_contra nw
    have bound := (D.stable y hy w orth).2
    rw [← hessian_eq,hw',real_inner_smul_left,real_inner_self_eq_norm_sq] at bound
    exact (not_lt_of_ge bound) (mul_lt_mul_of_pos_right (D.top_sep y hy) (sq_pos_of_pos (norm_pos_iff.mpr nw)))
  exact ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap inj).toContinuousLinearEquiv,rfl⟩

private theorem pencil_smooth (D : Data m q) (e : Vec (q+1)) (y : Vec m) (hy : y ∈ D.openSet) :
    ContDiffAt ℝ ∞ (pencil D e) y := by
  have sreg := (D.smoothS y hy).contDiffAt (D.isOpen.mem_nhds hy)
  exact ((sreg.smul contDiffAt_const).sub (smooth_hessian D).contDiffAt).add contDiffAt_const

private def gaugeRaw (D : Data m q) (e : Vec (q+1)) (y : Vec m) :=
  (pencil D e y).inverse e

private def gauge (D : Data m q) (e : Vec (q+1)) (y : Vec m) :=
  ‖gaugeRaw D e y‖⁻¹ • gaugeRaw D e y

private theorem gauge_identity (D : Data m q) (e : Vec (q+1)) (y : Vec m)
    (hy : y ∈ D.openSet) (inv : (pencil D e y).IsInvertible) :
    D.v y = inner ℝ e (D.v y) • gaugeRaw D e y := by
  have eq : pencil D e y (D.v y) = inner ℝ e (D.v y) • e := by
    rw [pencil_apply,hessian_eq,D.eig y hy,sub_self,zero_add]
  calc
    _ = (pencil D e y).inverse (pencil D e y (D.v y)) := (inv.inverse_apply_self _).symm
    _ = _ := by rw [eq,map_smul]; rfl

private theorem raw_ne (D : Data m q) (e : Vec (q+1)) (y : Vec m)
    (hy : y ∈ D.openSet) (inv : (pencil D e y).IsInvertible) : gaugeRaw D e y ≠ 0 := by
  intro hn
  have hv := gauge_identity D e y hy inv
  rw [hn,smul_zero] at hv
  have hu := D.unit y hy
  simp [hv] at hu

private theorem gauge_sign (D : Data m q) (e : Vec (q+1)) (y : Vec m)
    (hy : y ∈ D.openSet) (inv : (pencil D e y).IsInvertible) :
    D.v y = gauge D e y ∨ D.v y = -gauge D e y := by
  let c := inner ℝ e (D.v y)
  let n := gaugeRaw D e y
  have hv : D.v y = c • n := gauge_identity D e y hy inv
  have cn := congrArg norm hv
  rw [D.unit y hy,norm_smul,Real.norm_eq_abs] at cn
  have hn : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr (raw_ne D e y hy inv)
  have hc : |c| = ‖n‖⁻¹ := by rw [← one_div,eq_div_iff hn]; exact cn.symm
  rcases le_total 0 c with pos | neg
  · left
    rw [abs_of_nonneg pos] at hc
    exact hv.trans (congrArg (fun t : ℝ => t • n) hc)
  · right
    rw [abs_of_nonpos neg] at hc
    change D.v y = -(‖n‖⁻¹ • n)
    rw [hv,← neg_smul,← hc,neg_neg]

private theorem gauge_smooth (D : Data m q) (e : Vec (q+1)) (y : Vec m)
    (hy : y ∈ D.openSet) (inv : (pencil D e y).IsInvertible) : ContDiffAt ℝ ∞ (gauge D e) y := by
  have hi := inv.contDiffAt_map_inverse (𝕜 := ℝ) (n:=∞)
  have raw : ContDiffAt ℝ ∞ (gaugeRaw D e) y :=
    (hi.comp y (pencil_smooth D e y hy)).clm_apply contDiffAt_const
  have ne := raw_ne D e y hy inv
  exact ((raw.norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)).smul raw

/-- Smooth local orientation of the critical eigenspace. The originally
specified representative can change its sign at every point. -/
theorem local_unit_eigenvector (D : Data m q) (y₀ : Vec m) (h₀ : y₀ ∈ D.openSet) :
    ∃ (U : Set (Vec m)) (u : Vec m → Vec (q+1)), IsOpen U ∧ y₀ ∈ U ∧ U ⊆ D.openSet ∧
      ContDiffOn ℝ ∞ u U ∧ u y₀ = D.v y₀ ∧ ∀ y ∈ U, ‖u y‖ = 1 ∧
        hessian D y (u y) = D.s y • u y ∧ (D.v y = u y ∨ D.v y = -u y) := by
  let e := D.v y₀
  have ib := pencil_base D y₀ h₀
  have near : ∀ᶠ y in 𝓝 y₀, y ∈ D.openSet ∧ (pencil D e y).IsInvertible :=
    (show ∀ᶠ y in 𝓝 y₀, y ∈ D.openSet from D.isOpen.mem_nhds h₀).and
      ((pencil_smooth D e y₀ h₀).continuousAt.tendsto.eventually ib.eventually_nhds)
  obtain ⟨U,subU,opU,memU⟩ := mem_nhds_iff.mp near
  refine ⟨U,gauge D e,opU,memU,fun y hy => (subU hy).1,fun y hy =>
    (gauge_smooth D e y (subU hy).1 (subU hy).2).contDiffWithinAt,?_,?_⟩
  · have size : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq,D.unit y₀ h₀]; norm_num
    have raw := gauge_identity D e y₀ h₀ ib
    change e = inner ℝ e e • gaugeRaw D e y₀ at raw
    rw [size,one_smul] at raw
    unfold gauge
    rw [← raw,D.unit y₀ h₀,inv_one,one_smul]
  · intro y hy
    obtain ⟨inD,inv⟩ := subU hy
    have sign := gauge_sign D e y inD inv
    have eq := D.eig y inD
    rw [← hessian_eq] at eq
    refine ⟨?_,?_,sign⟩
    · rcases sign with pos | neg
      · rw [← pos,D.unit y inD]
      · simpa [neg] using D.unit y inD
    · rcases sign with pos | neg
      · simpa [pos] using eq
      · simpa [neg] using eq

/-- The orthogonal projection on the critical line in the original coordinates. -/
def topProjector (D : Data m q) (y : Vec m) : Vec (q+1) →L[ℝ] Vec (q+1) :=
  InnerProductSpace.rankOne ℝ (D.v y) (D.v y)

theorem topProjector_apply (D : Data m q) (y : Vec m) (w : Vec (q+1)) :
    topProjector D y w = inner ℝ (D.v y) w • D.v y := rfl

theorem topProjector_smooth (D : Data m q) : ContDiffOn ℝ ∞ (topProjector D) D.openSet := by
  intro y hy
  obtain ⟨U,u,op,inside,_,reg,_,same⟩ := local_unit_eigenvector D y hy
  have smooth := (reg y inside).contDiffAt (op.mem_nhds inside)
  have smoothP : ContDiffAt ℝ ∞ (fun z => InnerProductSpace.rankOne ℝ (u z) (u z)) y := by
    let R : Vec (q+1) →L[ℝ] Vec (q+1) →L[ℝ] Vec (q+1) →L[ℝ] Vec (q+1) :=
      InnerProductSpace.rankOne ℝ
    exact (R.contDiff.contDiffAt.comp y smooth).clm_apply smooth
  apply ContDiffAt.contDiffWithinAt (smoothP.congr_of_eventuallyEq _)
  filter_upwards [op.mem_nhds inside] with z hz
  rcases (same z hz).2.2 with pos | neg
  · simp [topProjector,pos]
  · simp [topProjector,neg]

/-- At every base point both arguments may range over the same neighborhood;
the target norm is the operator norm, uniformly over all normal directions. -/
theorem topProjector_locally_lipschitz (D : Data m q) (y : Vec m) (hy : y ∈ D.openSet) :
    ∃ (K : NNReal) (U : Set (Vec m)), IsOpen U ∧ y ∈ U ∧ U ⊆ D.openSet ∧
      LipschitzOnWith K (topProjector D) U := by
  have smooth := ((topProjector_smooth D y hy).contDiffAt (D.isOpen.mem_nhds hy))
  obtain ⟨K,t,ht,hK⟩ := (smooth.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  obtain ⟨U,subU,op,inside⟩ := mem_nhds_iff.mp (inter_mem ht (D.isOpen.mem_nhds hy))
  exact ⟨K,U,op,inside,fun z hz => (subU hz).2,hK.mono (fun z hz => (subU hz).1)⟩

#print axioms local_unit_eigenvector
#print axioms topProjector_smooth
#print axioms topProjector_locally_lipschitz

end EoS.R5.Flat.Spectrum

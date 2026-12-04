module
public import EoS.R5ConeCriticalStep
public import EoS.R5ConeEntryDefect

/- Target: carry the signed critical normal to the next footpoint without a
globally oriented eigenline. Progress: quadratic angle error and the genuine
cone-map expansion. Next: use the transported signs in the pair law. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Critical
open Flat (Vec Pt)
open Set
variable {m q : ℕ}

def orientation (D : Flat.Data m q) (y z : Vec m) : ℝ :=
  if 0 ≤ inner ℝ (D.v z) (D.v y) then 1 else -1

private theorem sign_error (D : Flat.Data m q) (y z : Vec m)
    (hy : y ∈ D.openSet) (hz : z ∈ D.openSet) (u : N q) :
    let η := orientation D y z
    (η=1 ∨ η= -1) ∧
    let P := ‖Flat.Spectrum.topProjector D z-Flat.Spectrum.topProjector D y‖
    |η*inner ℝ (D.v z) u-inner ℝ (D.v y) u| ≤
      P^2*‖u‖+P*‖Flat.perp D z u‖ := by
  let e := D.v y
  let v := D.v z
  let x := inner ℝ v u
  let c := inner ℝ v e
  let w := Flat.perp D z u
  let d := e-c • v
  let P := Flat.Spectrum.topProjector D z-Flat.Spectrum.topProjector D y
  have he : ‖e‖=1 := D.unit y hy
  have hv : ‖v‖=1 := D.unit z hz
  have cs : |c| ≤ 1 := by simpa [c,hv,he] using abs_real_inner_le_norm v e
  have xs : |x| ≤ ‖u‖ := by simpa [x,hv] using abs_real_inner_le_norm v u
  have relation : P e = -d := by
    change inner ℝ v e • v-inner ℝ e e • e = -(e-c • v)
    simp [c,he]
  have dist : ‖d‖ ≤ ‖P‖ := by simpa [relation,he] using P.le_opNorm e
  have d2 : ‖d‖^2 = 1-c^2 := by
    have dnorm := norm_sub_sq_real e (c • v)
    change ‖e-c • v‖^2 = _
    rw [dnorm,real_inner_smul_right,real_inner_comm v e,he,norm_smul,Real.norm_eq_abs,hv,mul_one,sq_abs]
    dsimp [c]
    ring
  have angle : 1-|c| ≤ ‖P‖^2 := by
    have sq := pow_le_pow_left₀ (norm_nonneg _) dist 2
    rw [d2] at sq
    nlinarith only [sq,mul_nonneg (abs_nonneg c) (sub_nonneg.mpr cs),sq_abs c]
  let η : ℝ := if 0 ≤ c then 1 else -1
  have choice : η=1 ∨ η= -1 := by dsimp [η]; split <;> simp
  have err : |η-c|=1-|c| := by
    dsimp [η]
    split_ifs with hc
    · rw [abs_of_nonneg hc,abs_of_nonneg (sub_nonneg.mpr ((le_abs_self c).trans cs))]
    · rw [abs_of_neg (lt_of_not_ge hc),abs_of_nonpos (by linarith [neg_abs_le c,cs])]
      ring
  have orth : inner ℝ v w = 0 := by simp [v,w,Flat.perp,inner_sub_right,real_inner_smul_right,D.unit z hz]
  have dot : inner ℝ e w = inner ℝ d w := by simp [d,inner_sub_left,real_inner_smul_left,orth]
  have raw : inner ℝ e u = x*c+inner ℝ d w := by
    have rep : x • v+w=u := by simp [x,w,v,Flat.perp]
    conv_lhs => rw [← rep,inner_add_right,real_inner_smul_right,real_inner_comm v e,dot]
  refine ⟨choice,?_⟩
  change |η*x-inner ℝ e u| ≤ _
  rw [raw,show η*x-(x*c+inner ℝ d w)=(η-c)*x-inner ℝ d w by ring]
  apply (abs_sub ..).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul (err ▸ angle) xs (abs_nonneg _) (sq_nonneg ‖P‖))
    ((abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right dist (norm_nonneg _)))

/-- The measured output coefficient can be oriented so its difference from
the frozen incoming projection is fourth order. Both full normal endpoints
have size O(δ) and the outgoing stable part has size O(δ²). -/
theorem signed_transport {mode : FiberBound} (D : Cone.Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ y ξ, 0 < δ → δ ≤ μ → y ∈ S →
      ‖ξ‖ ≤ A*δ → ‖Flat.perp D.flat y ξ‖ ≤ A*δ^2 →
      let z := step D (δ^2) (y,ξ)
      z.1 ∈ S → ‖z.2‖ ≤ A*δ → ‖Flat.perp D.flat z.1 z.2‖ ≤ A*δ^2 →
      let η := orientation D.flat y z.1
      (η=1 ∨ η= -1) ∧
        |η*inner ℝ (D.flat.v z.1) z.2-inner ℝ (D.flat.v y) z.2| ≤ C*δ^4 := by
  obtain ⟨J,_,_,_,lip⟩ := Flat.Covariance.coefficient_bounds D.flat hs sub
  obtain ⟨L,μ,hL,hμ,expansion⟩ := Slaving.actual_expansion D adm hs sub hA
  let K := (J:ℝ)*L
  have hK : 0 ≤ K := mul_nonneg J.coe_nonneg hL.le
  refine ⟨1+(K^2+K)*A,min 1 μ,by positivity,lt_min one_pos hμ,?_⟩
  intro δ y ξ hd ht hy hn hw
  dsimp only
  intro hz hnext stable
  let z := step D (δ^2) (y,ξ)
  let P := Flat.Spectrum.topProjector D.flat z.1-Flat.Spectrum.topProjector D.flat y
  have dy := (expansion δ y ξ hd (le_min_iff.mp ht).2 hy hn hw).1
  have pd : ‖P‖ ≤ K*δ^2 := by
    apply (lip.norm_sub_le hz hy).trans
    apply (mul_le_mul_of_nonneg_left dy J.coe_nonneg).trans
    dsimp [K]; rw [mul_assoc]
  obtain ⟨hη,err⟩ := sign_error D.flat y z.1 (sub hy) (sub hz) z.2
  refine ⟨hη,err.trans ?_⟩
  have p2 := pow_le_pow_left₀ (norm_nonneg _) pd 2
  apply (add_le_add (mul_le_mul p2 hnext (norm_nonneg _) (sq_nonneg _))
    (mul_le_mul pd stable (norm_nonneg _) (mul_nonneg hK (sq_nonneg δ)))).trans
  nlinarith only [mul_le_mul_of_nonneg_right (le_min_iff.mp ht).1
    (show 0≤K^2*A*δ^4 by positivity),pow_nonneg hd.le 4]

/-- The measured next critical coefficient, with the exact current stable
graph substituted. Only the exponentially decaying entrance mismatch and
the cubic slaving defect remain in the explicitly displayed last term. -/
theorem signed_cubic_step {mode : FiberBound} (D : Cone.Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ y ξ, 0 < δ → δ ≤ μ → y ∈ S →
      ‖ξ‖ ≤ A*δ → ‖Flat.perp D.flat y ξ‖ ≤ A*δ^2 →
      let z := step D (δ^2) (y,ξ)
      let x := inner ℝ (D.flat.v y) ξ
      let x' := inner ℝ (D.flat.v z.1) z.2
      z.1 ∈ S → ‖z.2‖ ≤ A*δ → ‖Flat.perp D.flat z.1 z.2‖ ≤ A*δ^2 →
      |orientation D.flat y z.1*x' - ((1-D.flat.s y)*x - 3*Flat.phi D.flat y*x^2 -
        4*Flat.psiEff D.flat y*x^3 - δ^2*tilt D.flat y - δ^2*x*linearTilt D.flat y -
        x*inner ℝ (Flat.cubicVector D.flat y) (Slaving.error D (δ^2) (y,ξ)))| ≤ C*δ^4 := by
  obtain ⟨J,c,hJ,hc,frozen⟩ := frozen_projection D adm hs sub hA
  obtain ⟨L,μ,hL,hμ,move⟩ := signed_transport D adm hs sub hA
  refine ⟨L+J,min c μ,add_pos hL hJ,lt_min hc hμ,?_⟩
  intro δ y ξ hd ht hy hn hw
  dsimp only
  intro hz hnext stable
  let z := step D (δ^2) (y,ξ)
  let x := inner ℝ (D.flat.v y) ξ
  let a := orientation D.flat y z.1 * inner ℝ (D.flat.v z.1) z.2
  let b := inner ℝ (D.flat.v y) z.2
  let w := Flat.perp D.flat y ξ
  let v := Flat.cubicVector D.flat y
  let p := (1-D.flat.s y)*x-3*Flat.phi D.flat y*x^2-δ^2*tilt D.flat y
  let r := 4*quartic D.flat y*x^3+x*inner ℝ v w+δ^2*x*tiltHess D.flat y
  have f := frozen δ y ξ hd (le_min_iff.mp ht).1 hy hn hw
  have m := (move δ y ξ hd (le_min_iff.mp ht).2 hy hn hw hz hnext stable).2
  have g : |b-(p-r)| ≤ J*δ^4 := by
    refine Eq.trans_le (congrArg abs ?_) f
    dsimp only [p,r]
    ring
  have elim := eliminate_stable D.flat y (sub hy) (δ^2) x w
  have eqn : (1-D.flat.s y)*x-3*Flat.phi D.flat y*x^2-
      4*Flat.psiEff D.flat y*x^3-δ^2*tilt D.flat y-δ^2*x*linearTilt D.flat y-
      x*inner ℝ v (Slaving.error D (δ^2) (y,ξ)) = p-r := by
    change _ - x*inner ℝ (Flat.cubicVector D.flat y) (w-Slaving.graph D.flat (δ^2) x y) = p-r
    dsimp only [p,r,v]
    linarith only [elim]
  change |a-_| ≤ _
  rw [eqn,show a-(p-r)=(a-b)+(b-(p-r)) by ring]
  exact (abs_add_le ..).trans ((add_le_add m g).trans (by ring_nf; exact le_rfl))

#print axioms signed_transport
#print axioms signed_cubic_step
end EoS.R5.Cone.Critical

module
public import EoS.R5ConeOrientedCoefficients
public import EoS.R5ConeCriticalTransient

/- Goal: show the physical phase coefficients vary at order δ² in the
transported eigenline. Progress: compact one-step bound. Next: use the
same coefficients in the actual transient phase recursion. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Critical
open Flat (Vec Pt)
open Set CriticalLog
variable {m q : ℕ}

def phaseCenter (D : Flat.Data m q) (y : Vec m) := -tilt D y / D.s y
def phaseSharp (D : Flat.Data m q) (δ : ℝ) (y : Vec m) := (D.s y-2)/δ
def phaseQuadratic (D : Flat.Data m q) (δ : ℝ) (y : Vec m) :=
  quadraticChange δ (phaseSharp D δ y) (-3*Flat.phi D y)

theorem signed_field_bounds (D : Flat.Data m q) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.openSet) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ S, |tilt D y| ≤ C ∧ |-3*Flat.phi D y| ≤ C ∧
      |phaseCenter D y| ≤ C := by
  obtain ⟨P,hP⟩ := hs.bddAbove_image (((Slaving.cubicVector_smooth D).continuousOn.mono sub).norm)
  obtain ⟨G,hG⟩ := hs.bddAbove_image (Slaving.drive_gradient_smooth D).continuous.norm.continuousOn
  let C := max 1 (max P G)
  have pC : P ≤ C := (le_max_left ..).trans (le_max_right ..)
  have gC : G ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,le_max_left ..,?_⟩
  intro y hy
  have v := D.unit y (sub hy)
  have ps : |inner ℝ (Flat.cubicVector D y) (D.v y)| ≤ C := (abs_real_inner_le_norm ..).trans
    (by simpa [v] using (hP (mem_image_of_mem _ hy)).trans pC)
  have tiltId : tilt D y = inner ℝ (Flat.VectorCenter.normalGrad D.h (y,0)) (D.v y) := by
    rw [Flat.VectorCenter.normalGrad,Flat.grad_pairing]; rfl
  have tb : |tilt D y| ≤ C := by
    rw [tiltId]
    exact (abs_real_inner_le_norm ..).trans (by simpa [v] using (hG (mem_image_of_mem _ hy)).trans gC)
  have sy := D.top_sep y (sub hy)
  have sy1 : 1 ≤ D.s y := by linarith [D.gap_le_one]
  refine ⟨tb,?_,?_⟩
  · rw [Flat.phi,abs_mul,abs_div]
    norm_num
    linarith [show 1 ≤ C from le_max_left ..]
  · rw [phaseCenter,abs_div,abs_neg,abs_of_pos (by linarith : 0 < D.s y)]
    exact (div_le_self (abs_nonneg _) sy1).trans tb

/-- The measured next center and quadratic coordinate use the same sign as
the transported raw amplitude. Constants are uniform on the compact set. -/
theorem phase_coefficient_step {mode : FiberBound} (D : Cone.Data m q)
    (adm : AdmissibleFor mode D.flat D.remainder) {S : Set (Vec m)}
    (hs : IsCompact S) (sub : S ⊆ D.flat.openSet) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 1 ≤ C ∧ 0 < μ ∧ ∀ δ y ξ, 0 < δ → δ ≤ μ → y ∈ S →
      ‖ξ‖ ≤ A*δ → ‖Flat.perp D.flat y ξ‖ ≤ A*δ^2 →
      let z := (step D (δ^2) (y,ξ)).1
      z ∈ S → |D.flat.s z-2| ≤ A*δ →
      let η := orientation D.flat y z
      |η*phaseCenter D.flat z-phaseCenter D.flat y| ≤ C*δ^2 ∧
      |η*phaseQuadratic D.flat δ z-phaseQuadratic D.flat δ y| ≤ C*δ^2 := by
  obtain ⟨V,μ,hV,hμ,motion⟩ := Slaving.actual_expansion D adm hs sub hA
  obtain ⟨L,hL,field⟩ := signed_fields D.flat hs sub
  obtain ⟨H,hH,bounds⟩ := signed_field_bounds D.flat hs sub
  obtain ⟨J,lip,_⟩ := Flat.Covariance.coefficient_bounds D.flat hs sub
  let M := 1+A+H+3*L*V+(J:ℝ)*V
  have jm : 0 ≤ (J:ℝ)*V := mul_nonneg J.coe_nonneg hV.le
  have lv : 0 ≤ L*V := mul_nonneg hL.le hV.le
  have hm : 1 ≤ M := by dsimp [M]; linarith
  let C := M+2*M^2 + L*V + H*((J:ℝ)*V)
  have hC : M+2*M^2 ≤ C := by dsimp [C]; linarith [mul_nonneg (by linarith : 0 ≤ H) jm]
  refine ⟨C,(min 1 μ),hm.trans ((le_add_of_nonneg_right (by positivity)).trans hC),lt_min one_pos hμ,?_⟩
  intro δ y ξ hd ht hy nx wx z hz sharp η
  have dy : ‖z-y‖ ≤ V*δ^2 := (motion δ y ξ hd (le_min_iff.mp ht).2 hy nx wx).1
  have e := (field y hy z hz).trans (mul_le_mul_of_nonneg_left dy hL.le)
  have f : |η*Flat.phi D.flat z-Flat.phi D.flat y| ≤ L*(V*δ^2) := by
    linarith only [e,abs_nonneg (η*tilt D.flat z-tilt D.flat y)]
  have g : |η*tilt D.flat z-tilt D.flat y| ≤ L*(V*δ^2) := by
    linarith only [e,abs_nonneg (η*Flat.phi D.flat z-Flat.phi D.flat y)]
  have ds := (lip.norm_sub_le hz hy).trans (mul_le_mul_of_nonneg_left dy J.coe_nonneg)
  rw [Real.norm_eq_abs] at ds
  have sy : 1 ≤ D.flat.s y := by linarith [D.flat.top_sep y (sub hy),D.flat.gap_le_one]
  have sz : 1 ≤ D.flat.s z := by linarith [D.flat.top_sep z (sub hz),D.flat.gap_le_one]
  have sp : 0 < D.flat.s y := by linarith
  have zp : 0 < D.flat.s z := by linarith
  constructor
  · let β := phaseCenter D.flat y
    have eqn : η*phaseCenter D.flat z-β =
        (-(η*tilt D.flat z-tilt D.flat y)-β*(D.flat.s z-D.flat.s y))/D.flat.s z := by
      dsimp [β,phaseCenter]
      field_simp [sp.ne',zp.ne']
      ring
    rw [eqn,abs_div,abs_of_pos zp]
    apply (div_le_self (abs_nonneg _) sz).trans
    apply (abs_sub ..).trans
    rw [abs_neg,abs_mul]
    have b := (bounds y hy).2.2
    have term := mul_le_mul b ds (abs_nonneg _) (by linarith)
    dsimp only [C]
    nlinarith only [term,g,mul_nonneg (show 0 ≤ M+2*M^2 by positivity) (sq_nonneg δ)]
  · have hA' : |-3*Flat.phi D.flat y| ≤ M := (bounds y hy).2.1.trans (by dsimp [M]; linarith)
    have dp : |phaseSharp D.flat δ z-phaseSharp D.flat δ y| ≤ M*δ := by
      rw [phaseSharp,phaseSharp,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hd]
      apply (div_le_iff₀ hd).mpr
      have jM : (J:ℝ)*V ≤ M := by dsimp [M]; linarith
      nlinarith only [ds,mul_le_mul_of_nonneg_right jM (sq_nonneg δ)]
    have hp : |phaseSharp D.flat δ z| ≤ M := by
      rw [phaseSharp,abs_div,abs_of_pos hd]
      exact ((div_le_iff₀ hd).mpr sharp).trans (by dsimp [M]; linarith)
    have da : |η*(-3*Flat.phi D.flat z)-(-3*Flat.phi D.flat y)| ≤ M*δ^2 := by
      rw [show η*(-3*Flat.phi D.flat z)-(-3*Flat.phi D.flat y) =
        -3*(η*Flat.phi D.flat z-Flat.phi D.flat y) by ring,abs_mul]
      norm_num
      have eM : 3*L*V ≤ M := by dsimp [M]; linarith
      nlinarith only [f,mul_le_mul_of_nonneg_right eM (sq_nonneg δ)]
    have quad := coefficient_moves hm hd.le (le_min_iff.mp ht).1 hp hA' da dp
    have eqn : η*phaseQuadratic D.flat δ z = quadraticChange δ (phaseSharp D.flat δ z)
        (η*(-3*Flat.phi D.flat z)) := by dsimp [phaseQuadratic,quadraticChange]; ring
    rw [eqn]
    exact quad.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg δ))

#print axioms signed_field_bounds
#print axioms phase_coefficient_step
end EoS.R5.Cone.Critical

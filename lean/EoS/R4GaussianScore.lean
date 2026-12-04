module

public import EoS.R4GaussianSquare
public import EoS.R4GaussianScoreStatement

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss
open MeasureTheory ProbabilityTheory

private theorem slow_error {D : Data} {δ L : ℝ} {Q P V W : Plane}
    (p : ‖Q-P-δ^2 • rhs D P‖≤L*δ^3)
    (v : ‖V-W-δ^2 • rhs D W‖≤L*δ^3)
    (lip : ‖rhs D P-rhs D W‖≤L*‖P-W‖) :
    ‖(Q-V)-(P-W)‖≤L*δ^2*‖P-W‖+2*L*δ^3 := by
  let A := Q-P-δ^2 • rhs D P
  let B := V-W-δ^2 • rhs D W
  let H := δ^2 • (rhs D P-rhs D W)
  have eq : (Q-V)-(P-W)=(A-B)+H := by dsimp [A,B,H]; rw [smul_sub]; abel
  have b := norm_add_le (A-B) H
  have d := norm_sub_le A B
  have l : ‖H‖≤δ^2*(L*‖P-W‖) := by
    dsimp [H]; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg δ)]
    exact mul_le_mul_of_nonneg_left lip (sq_nonneg δ)
  rw [eq]; linarith only [b,d,p,v,l]

private theorem error_radius {e : Plane} {r : ℝ} (hr : 0<r) (low : Gaussian.square e/r^2<1) : ‖e‖≤r := by
  have q := (div_lt_one (sq_pos_of_pos hr)).mp low
  nlinarith only [q,Gaussian.norm_square e,norm_nonneg e,hr]

private theorem score_after {O C V : Plane} {r θ R κ : ℝ} (hr : 0<r) (hrθ : r≤θ-κ)
    (obs : ‖O-C‖+R≤κ) (bad : θ≤R+‖O-V‖) :
    1≤Gaussian.square (C-V)/r^2 := by
  have tri := norm_add_le (O-C) (C-V)
  rw [sub_add_sub_cancel] at tri
  have lo : r≤‖C-V‖ := by linarith only [tri,hrθ,obs,bad]
  apply (one_le_div (sq_pos_of_pos hr)).mpr
  exact (pow_le_pow_left₀ hr.le lo 2).trans (Gaussian.norm_square _)


theorem score_bounds {D : Data} {Y : ℝ→ℝ} {J : ℝ→Point→ℝ} (δ E θ r : ℝ) (i : ℕ) (p : Point) :
    0≤score D Y J δ E θ r i p ∧ score D Y J δ E θ r i p≤1 := by
  unfold score; split
  · norm_num
  · exact ⟨le_min zero_le_one (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg r)),min_le_left ..⟩

theorem score_transition : ScoreTransition := by
  intro L r a hl hr hr1 ha
  obtain ⟨H,hH,one⟩ := Gaussian.square_transition L r a hl hr hr1 ha
  refine ⟨H,hH,?_⟩
  intro D Y J δ τ E θ i p hp ht margin jet lt
  let t := (i:ℝ)*δ^2
  let q := gd D (δ^2) p
  let W := refPath D Y E t
  let V := refPath D Y E (t+δ^2)
  let P : Plane := (p.z,J δ p)
  let Q : Plane := (q.z,J δ q)
  let e := P-W
  let d := Q-V
  let x (g : ℝ) := kick q ((δ*τ)*g)
  let inc (g : ℝ) := J δ (x g)-J δ q
  let S (g : ℝ) := score D Y J δ E θ r (i+1) (x g)
  have old : ¬bad D δ Y E θ i p := by
    intro b; simp [score,b] at lt
  have unsat : Gaussian.square e/r^2 < 1 := by
    rw [score,ite_eq_right old] at lt
    exact (min_lt_iff.mp lt).resolve_left (lt_irrefl _)
  have se : score D Y J δ E θ r i p=Gaussian.square e/r^2 := by
    rw [score,ite_eq_right old]; exact min_eq_right unsat.le
  obtain ⟨_,pstep,vstep,lip,move⟩ := jet
  have drift : ‖d-e‖≤L*δ^2*‖e‖+2*L*δ^3 := slow_error pstep vstep lip
  have time : ((i+1:ℕ):ℝ)*δ^2=t+δ^2 := by dsimp [t]; push_cast; ring
  have eff (g : ℝ) : Gaussian.square (err D Y J δ E (i+1) (x g)) = d.1^2+(d.2+inc g)^2 := by
    unfold Gaussian.square err
    rw [time]
    change (q.z-V.1)^2+(J δ (x g)-V.2)^2= (q.z-V.1)^2+(J δ q-V.2+(J δ (x g)-J δ q))^2
    ring
  have loc (g : ℝ) (ng : |τ*g|≤a) : |inc g|≤L*|τ*g| ∧ |inc g+inc (-g)|≤L*(τ*g)^2 ∧
        S g≤(d.1^2+(d.2+inc g)^2)/r^2 := by
    have m := move (τ*g) ng
    change (kick q (δ*(τ*g))).x≠0 ∧ _ at m
    rw [←mul_assoc] at m
    obtain ⟨n,obs',plus,both⟩ := m
    refine ⟨plus,?_,?_⟩
    · simpa only [inc,x,mul_neg,neg_mul,mul_assoc] using both
    rw [←eff]
    by_cases b : bad D δ Y E θ (i+1) (x g)
    · rw [show S g=1 by simp [S,score,b]]
      have bv := b.resolve_left n
      change θ≤|(x g).r|+‖obs D (δ^2) (x g)-refPath D Y E (((i+1:ℕ):ℝ)*δ^2)‖ at bv
      exact score_after hr (by linarith only [margin]) obs' bv
    · simp only [S,score,b,ite_false]; exact min_le_right ..
  have estimate := one δ τ e d S inc hp ht (error_radius hr unsat) drift
    (fun g => score_bounds δ E θ r (i+1) (x g)) loc
  rw [se]
  simpa only [mul_div_assoc] using estimate

example : type_of% score_transition = ScoreTransition := rfl
#print axioms score_transition
end EoS.R4.Gauss

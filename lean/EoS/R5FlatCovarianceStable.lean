module
public import EoS.R5FlatStableStep

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Covariance
open Set Filter Metric
open scoped Topology
variable {m q : ℕ}

private def step (D : Data m q) (C ε : ℝ) (y : Vec m) (x : Vec (q+1)) : Prop :=
  let z := gd D ε (y,x)
  ‖perp D z.1 z.2‖ ≤ (1-D.gap)*‖perp D y x‖+C*(ε+‖x‖^2)

/-- One pair of constants for the full compact set, allowing an orbit to pass
from one local spectral chart to the next without restarting the recurrence. -/
theorem compact_stable_step (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ D.openSet) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ ε y x, 0 ≤ ε → ε < ρ → y ∈ K → ‖x‖ < ρ →
      let z := gd D ε (y,x)
      ‖perp D z.1 z.2‖ ≤ (1-D.gap)*‖perp D y x‖+C*(ε+‖x‖^2) := by
  let P (U : Set (Vec m)) := ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ ε y x,
    0 ≤ ε → ε < ρ → y ∈ U → ‖x‖ < ρ → step D C ε y x
  change P K
  refine hk.induction_on (p:=P) ?_ ?_ ?_ ?_
  · exact ⟨1,1,one_pos,one_pos,fun _ _ _ _ _ h => False.elim h⟩
  · rintro U V incl ⟨C,r,hC,hr,H⟩
    exact ⟨C,r,hC,hr,fun ε y x he hes hy hx => H ε y x he hes (incl hy) hx⟩
  · rintro U V ⟨A,r,hA,hr,H⟩ ⟨B,s,hB,hs,G⟩
    refine ⟨max A B,min r s,hA.trans_le (le_max_left _ _),lt_min hr hs,?_⟩
    intro ε y x he hes hy hx
    have weaken {a : ℝ} (ha : a ≤ max A B) (h : step D a ε y x) : step D (max A B) ε y x :=
      h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (by positivity)))
    rcases hy with hy|hy
    · exact weaken (le_max_left ..) (H ε y x he (lt_min_iff.mp hes).1 hy (lt_min_iff.mp hx).1)
    · exact weaken (le_max_right ..) (G ε y x he (lt_min_iff.mp hes).2 hy (lt_min_iff.mp hx).2)
  · intro y hy
    obtain ⟨C,r,hC,hr,H⟩ := Stable.one_step D y (sub hy)
    refine ⟨ball y r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hr),C,r,hC,hr,?_⟩
    intro ε z x he hes hz hx
    exact (H ε z x he hes (by simpa [mem_ball,dist_eq_norm] using hz) hx).2

/-- A bounded normal of order √ε and stable entry of order ε imply an O(ε)
stable component for each actual iterate in the entire controlled prefix. -/
theorem stable_prefix (D : Data m q) {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ D.openSet)
    (A B : ℝ) (hA : 0 < A) :
    ∃ S μ : ℝ, 0 < S ∧ 0 < μ ∧ ∀ (ε : ℝ) (p : Pt m q) (n : ℕ),
      0 < ε → ε ≤ μ → ‖perp D p.1 p.2‖ ≤ B*ε →
      (∀ j < n, let z := (gd D ε)^[j] p
        z.1 ∈ K ∧ ‖z.2‖ ≤ A*Real.sqrt ε) →
      let z := (gd D ε)^[n] p
      ‖perp D z.1 z.2‖ ≤ S*ε := by
  obtain ⟨C,r,hC,hr,one⟩ := compact_stable_step D hk sub
  let S := max B (C*(1+A^2)/D.gap)
  have sp : 0 < S := lt_of_lt_of_le (div_pos (mul_pos hC (by positivity)) D.gap_pos) (le_max_right ..)
  refine ⟨S, min (r/2) ((r/(2*A))^2), sp,by positivity,?_⟩
  intro ε p n he hs init path
  have er : ε < r := (le_min_iff.mp hs).1.trans_lt (by linarith)
  have sq : (Real.sqrt ε)^2 = ε := Real.sq_sqrt he.le
  have nr : A*Real.sqrt ε < r := by
    have sr : Real.sqrt ε ≤ r/(2*A) := (Real.sqrt_le_iff).mpr ⟨by positivity,(le_min_iff.mp hs).2⟩
    have s := (le_div_iff₀ (by positivity : 0 < 2*A)).mp sr
    linarith
  have supply : C*(1+A^2) ≤ D.gap*S := by
    have H := (div_le_iff₀ D.gap_pos).mp (show C*(1+A^2)/D.gap ≤ S from le_max_right ..)
    linarith
  let z (j : ℕ) := (gd D ε)^[j] p
  change ‖perp D (z n).1 (z n).2‖ ≤ S*ε
  induction n with
  | zero => exact init.trans (mul_le_mul_of_nonneg_right (le_max_left ..) he.le)
  | succ n ih =>
    have prev := ih (fun j hj => path j (Nat.lt_succ_of_lt hj))
    obtain ⟨mem,hn⟩ := path n (Nat.lt_succ_self n)
    have next_eq : z (n+1) = gd D ε (z n) := Function.iterate_succ_apply' ..
    rw [next_eq]
    have kick := one ε (z n).1 (z n).2 he.le er mem (hn.trans_lt nr)
    have ns : ‖(z n).2‖^2 ≤ A^2*ε := by
      simpa only [mul_pow,sq] using pow_le_pow_left₀ (norm_nonneg _) hn 2
    apply kick.trans
    calc
      _ ≤ (1-D.gap)*(S*ε)+C*(ε+A^2*ε) := add_le_add
        (mul_le_mul_of_nonneg_left prev (sub_nonneg.mpr D.gap_le_one))
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl ns) hC.le)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right supply he.le]

#print axioms compact_stable_step
#print axioms stable_prefix
end EoS.R5.Flat.Covariance

module
public import EoS.R5ConeOddSeed
public import EoS.R5ConePrefixGain
public import EoS.R5ConePairSum

/-! Goal: sum the corrected local phase law on a genuine physical prefix.
Progress: comparison to the exact integral gain, with both parities and the
geometric stable entrance. Next: remove the box by continuation. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Confinement
open Flat (Vec Pt)
open Set
variable {m q : ℕ}

/-- The correction is a single function throughout the prefix. All the
weights and the drift are the physical ones at the incoming footpoint. -/
def LocalActionPair (D : Data m q) (K : Set (Vec m)) (A B : ℝ) : Prop :=
  ∃ (J : ℝ → Pt m q → ℝ) (C μ : ℝ), 0<C ∧ 0<μ ∧
    (∀ δ z, 0<δ → δ≤μ → PhaseBox D K A δ z → |J δ z-action D (δ^2) z|≤C*δ) ∧
    ∀ δ (p : Pt m q) (j : ℕ), 0<δ → δ≤μ → ‖Flat.perp D.flat p.1 p.2‖≤B*δ^2 →
      let z (i : ℕ) := (step D (δ^2))^[i] p
      (∀ i≤j+2, PhaseBox D K A δ (z i)) →
      |J δ (z (j+2))-Real.exp (2*δ^2*kappa D (z j).1)*J δ (z j)|≤
        C*(δ^3+δ^2*(1-D.flat.gap)^j)

theorem drift_on_prefix {mode : FiberBound} (D : Data m q) (adm : AdmissibleFor mode D.flat D.remainder)
    {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ regular D) {T : ℝ} {Y : ℝ → Vec m}
    (hT : 0≤T) (flow : Flow D T Y) (inK : ∀ t∈Icc 0 T, Y t∈K)
    {A B U : ℝ} (hA : 1≤A) (hB : 0≤B) (hU : 0≤U) (law : LocalActionPair D K A B) :
    ∃ H μ : ℝ, 0<H ∧ 0<μ ∧ ∀ δ (p : Pt m q) (k : ℕ), 0<δ → δ≤μ → (k:ℝ)*δ^2≤T →
      ‖p.1-Y 0‖≤B*δ → ‖Flat.perp D.flat p.1 p.2‖≤B*δ^2 → |action D (δ^2) p|≤U →
      let z (j : ℕ) := (step D (δ^2))^[j] p
      (∀ j≤k, PhaseBox D K A δ (z j)) →
      |action D (δ^2) (z k)-gain D Y (k*δ^2)*action D (δ^2) p|≤H*δ := by
  obtain ⟨J,C,c,hC,hc,gap,pair⟩ := law
  obtain ⟨G,hG,gBounds⟩ := gain_bounds D hk sub hT inK
  obtain ⟨X,x,hX,hx,pos⟩ := Position.prefix_position D adm hk sub hT flow inK (B:=B) (by linarith : 0≤A) hB
  obtain ⟨L,hL,gLaw⟩ := gain_comparison D hk sub hT flow inK hX.le
  obtain ⟨_,M,hM,obs⟩ := observation_bounds D hk sub hA
  obtain ⟨F,u,hF,hu,odd⟩ := first_action_step D adm hk sub (B:=B) hA
  let E := C+L*(M+C)
  let V := C+G*(C+F+L*U)
  let H := C+G*(V+G*E*(T+1/D.flat.gap))
  have gp : 0<G := by linarith
  have E0 : 0<E := by dsimp [E]; positivity
  have V0 : 0<V := by dsimp [V]; positivity
  have gapPos := D.flat.gap_pos
  refine ⟨H,min 1 (min c (min x u)),by dsimp [H]; positivity,by positivity,?_⟩
  intro δ p k hd ht endTime start entry initial z boxes
  obtain ⟨d1,dc,dx,du⟩ := le_min_iff.mp ht |>.imp_right le_min_iff.mp |>.imp_right (And.imp_right le_min_iff.mp)
  let t (j : ℕ) := (j:ℝ)*δ^2
  let g (j : ℕ) := gain D Y (t j)
  let value := action D (δ^2) p
  let jval (j : ℕ) := J δ (z j)
  have time (j : ℕ) (hj : j≤k) : t j∈Icc 0 T :=
    ⟨by dsimp [t]; positivity,(mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (sq_nonneg _)).trans endTime⟩
  have gb (j : ℕ) (hj : j≤k) : 1/G≤g j ∧ g j≤G := gBounds _ (time j hj)
  have gj (j : ℕ) : 0<g j := Real.exp_pos _
  have gapj (j : ℕ) (hj : j≤k) : |jval j-action D (δ^2) (z j)|≤C*δ := gap δ _ hd dc (boxes j hj)
  have lim (j : ℕ) (hj : j≤k) : |jval j|≤M+C := by
    have e := abs_add_le (jval j-action D (δ^2) (z j)) (action D (δ^2) (z j))
    rw [sub_add_cancel] at e
    linarith only [e,gapj j hj,(obs δ _ hd d1 (boxes j hj)).1,mul_le_mul_of_nonneg_left d1 hC.le]
  have seeds (j : ℕ) (hj : j≤k) (small : j≤1) : |jval j/g j-value|≤V*δ := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with rfl|rfl
    · have eq : g 0=1 := by simp [g,t]
      rw [eq,div_one]
      have cg : C≤V := by dsimp [V]; nlinarith only [mul_nonneg gp.le (by positivity : 0≤C+F+L*U)]
      exact (gapj 0 hj).trans (mul_le_mul_of_nonneg_right cg hd.le)
    · have first : z 1=step D (δ^2) p := by simp [z]
      have b := odd δ p hd du entry (boxes 0 (Nat.zero_le _)) (first ▸ boxes 1 hj)
      rw [←first] at b
      have e : |g 1-1| ≤ L*δ := by
        simpa [g,t] using (gLaw δ hd d1).1 (by simpa [t] using (time 1 hj).2)
      have sg : |(g 1-1)*value|≤L*δ*U := by rw [abs_mul]; exact mul_le_mul e initial (abs_nonneg _) (by positivity)
      have tri := abs_sub_le (jval 1) (action D (δ^2) (z 1)) value
      have tri' := abs_sub_le (jval 1) value (g 1*value)
      have diff : value-g 1*value = -((g 1-1)*value) := by ring
      rw [diff,abs_neg] at tri'
      have bnd : |jval 1-g 1*value|≤(C+F+L*U)*δ := by linarith only [tri',tri,gapj 1 hj,b,sg]
      rw [show jval 1/g 1-value=(jval 1-g 1*value)/g 1 by field_simp [(gj 1).ne'],abs_div,abs_of_pos (gj 1)]
      apply (div_le_iff₀ (gj 1)).mpr
      have low := (div_le_iff₀ gp).mp (gb 1 hj).1
      dsimp only [V]
      nlinarith only [bnd,mul_le_mul_of_nonneg_right low (by positivity : 0≤(C+F+L*U)*δ),
        mul_nonneg (mul_nonneg hC.le hd.le) (gj 1).le]
  have advances (j : ℕ) (hj : j+2≤k) :
      |jval (j+2)-(g (j+2)/g j)*jval j|≤E*(δ^3+δ^2*(1-D.flat.gap)^j) := by
    have h := pair δ p j hd dc entry (fun i hi => boxes i (hi.trans hj))
    have track := pos δ p j hd dx (time j (by omega)).2 start entry
      (fun i hi => ⟨(boxes i (by omega)).1,(boxes i (by omega)).2.1,(boxes i (by omega)).2.2.1⟩)
    have time2 : t (j+2)=t j+2*δ^2 := by simp [t,add_mul]
    have trueG := (gLaw δ hd d1).2 (t j) (z j).1 (time j (by omega)).1
      (by rw [←time2]; exact (time (j+2) hj).2) (boxes j (by omega)).1 track
    rw [←time2] at trueG
    let a := Real.exp (2*δ^2*kappa D (z j).1)
    let w := δ^3+δ^2*(1-D.flat.gap)^j
    change |g (j+2)/g j-a|≤L*δ^3 at trueG
    have linear : |(g (j+2)/g j-a)*jval j|≤L*δ^3*(M+C) := by
      rw [abs_mul]; exact mul_le_mul trueG (lim j (by omega)) (abs_nonneg _) (by positivity)
    have tri := abs_sub_le (jval (j+2)) (a*jval j) ((g (j+2)/g j)*jval j)
    rw [abs_sub_comm (a*jval j),←sub_mul] at tri
    change |jval (j+2)-a*jval j|≤C*w at h
    change _≤E*w
    dsimp only [E,w] at *
    nlinarith only [tri,h,linear,mul_nonneg (by positivity : 0≤L*(M+C)*δ^2)
      (pow_nonneg (sub_nonneg.mpr D.flat.gap_le_one) j)]
  have sum := pair_accumulation g jval value hd d1 gapPos D.flat.gap_le_one hG E0.le endTime gb seeds advances
  have last := abs_sub_le (action D (δ^2) (z k)) (jval k) (g k*value)
  rw [abs_sub_comm (action D (δ^2) (z k)) (jval k)] at last
  change |action D (δ^2) (z k)-g k*value|≤H*δ
  dsimp only [H]
  linarith only [last,gapj k le_rfl,sum]

#print axioms drift_on_prefix
end EoS.R5.Cone.Confinement

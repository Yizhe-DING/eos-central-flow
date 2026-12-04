module

public import EoS.R3ConfLocalStatement
public import EoS.Confinement

@[expose] public section
noncomputable section
namespace EoS.R3.Action

private theorem conf_step {x y t : ℝ} (ht : 0 < t) (hx : x ≠ 0) :
    let n := Confinement.step (t^2) (x,y)
    let l := Real.log (|x|/t)
    let u := y/t
    Real.log (|n.1|/t) = fastL t l u ∧ n.2/t = fastP 1 1 t l u := by
  dsimp only
  rw [Confinement.step_eq]
  dsimp only
  have hc : 0 < 1+y+y^2 := Confinement.multiplier_pos y
  have htu : t*(y/t) = y := by field_simp
  have hq : Real.exp (2*Real.log (|x|/t)) = x^2/t^2 := by
    rw [two_mul,Real.exp_add,Real.exp_log (div_pos (abs_pos.mpr hx) ht),←sq,div_pow,sq_abs]
  constructor
  · rw [fastL,htu,abs_mul,abs_neg,abs_of_pos hc, mul_div_assoc,Real.log_mul hc.ne'
      (div_pos (abs_pos.mpr hx) ht).ne', add_comm]
  · rw [fastP,hq]
    field_simp
    ring

theorem confinement_from_local (compact : ConfCompactStatement) (model : ConfLocalStatement) :
    ConfinementDriftStatement := by
  intro T M η hT hM hη
  obtain ⟨B,hB,μ,hμ,tube⟩ := compact T M hT hM
  obtain ⟨C,corr⟩ := model
  obtain ⟨L,hL,step⟩ := corr B hB
  let G := Real.exp (2*T)
  let N := L*(1+G+T*G)
  have hn : 0 < N := by dsimp [N,G]; positivity
  let ρ := min (1/L) (η/N)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  refine ⟨min μ (ρ^2),lt_min hμ (sq_pos_of_pos hρ),?_⟩
  intro ε E x he he' hE hEM hseed k hk
  let t := Real.sqrt ε
  have ht : 0 < t := Real.sqrt_pos.mpr he
  have ht2 : t^2=ε := Real.sq_sqrt he.le
  have hcap : t ≤ ρ := Real.sqrt_le_iff.mpr ⟨hρ.le,he'.trans (min_le_right _ _)⟩
  let o := Confinement.orbit ε (x,0)
  let l (i : ℕ) := Real.log (|(o i).1|/t)
  let u (i : ℕ) := (o i).2/t
  let F (i : ℕ) := envF 1 (l i) (u i)
  let Z (i : ℕ) := F i+t*C (l i) (u i)
  let g (i : ℕ) := Real.exp (2*((i:ℝ)*ε))
  have gPos (i : ℕ) : 0 < g i := Real.exp_pos _
  have gNext (i : ℕ) : g (i+1)=Real.exp (2*ε)*g i := by
    dsimp [g]; rw [←Real.exp_add,Nat.cast_succ]; congr 1; ring
  have gOne (i : ℕ) : 1 ≤ g i := Real.one_le_exp (by positivity)
  have bounds (i : ℕ) (hi : (i:ℝ)*ε ≤ T) := tube ε E x he (he'.trans (min_le_left _ _)) hE hEM hseed i hi
  have local' (i : ℕ) (hi : (i:ℝ)*ε ≤ T) :
      |Z (i+1)-Real.exp (2*ε)*Z i| ≤ L*t^3 := by
    obtain ⟨nz,hl,hu⟩ := bounds i hi
    have hh := (step (l i) (u i) hl hu).2.2 t ht (hcap.trans (min_le_left _ _))
    have pair := conf_step (t:=t) (y:=(o i).2) ht nz
    dsimp only at pair hh
    rw [ht2] at pair hh
    change l (i+1) = _ ∧ u (i+1) = _ at pair
    rw [←pair.1,←pair.2] at hh
    exact hh
  have propagated (i : ℕ) (hi : (i:ℝ)*ε ≤ T) :
      |Z i-g i*Z 0| ≤ (i:ℝ)*(L*t^3)*g i := by
    induction i with
    | zero => simp [g]
    | succ i ih =>
      have hi' : (i:ℝ)*ε ≤ T := by rw [Nat.cast_succ,add_mul] at hi; linarith
      have hp := ih hi'
      let a := Real.exp (2*ε)
      have ha : 0 ≤ a := (Real.exp_pos _).le
      have h := abs_add_le (Z (i+1)-a*Z i) (a*(Z i-g i*Z 0))
      rw [abs_mul,abs_of_nonneg ha] at h
      have eqn : Z (i+1)-g (i+1)*Z 0 =
          Z (i+1)-a*Z i + a*(Z i-g i*Z 0) := by rw [gNext]; dsimp [a]; ring
      rw [eqn]
      have h1 := local' i hi'
      have h2 := mul_le_mul_of_nonneg_left hp ha
      have h3 := mul_le_mul_of_nonneg_left (gOne (i+1)) (show 0 ≤ L*t^3 by positivity)
      rw [gNext] at h3 ⊢
      push_cast
      change _ ≤ ((i:ℝ)+1)*(L*t^3)*(a*g i)
      change L*t^3*1 ≤ L*t^3*(a*g i) at h3
      linarith only [h,h1,h2,h3]
  have gap (i : ℕ) (hi : (i:ℝ)*ε ≤ T) : |Z i-F i| ≤ t*L := by
    obtain ⟨_,hl,hu⟩ := bounds i hi
    simpa [Z, abs_mul,abs_of_pos ht] using
      (mul_le_mul_of_nonneg_left (step (l i) (u i) hl hu).1 ht.le)
  have gcap : g k ≤ G := Real.exp_le_exp.mpr (by linarith)
  have hG := mul_le_mul_of_nonneg_left gcap (show 0 ≤ t*L by positivity)
  have prod : (k:ℝ)*(L*t^3)*g k ≤ T*(L*t)*G := by
    have main := mul_le_mul hk gcap (gPos _).le hT
    have := mul_le_mul_of_nonneg_left main (show 0 ≤ L*t by positivity)
    rw [←ht2] at this
    linarith only [this]
  have tri := abs_add_le (F k-Z k) ((Z k-g k*Z 0)+g k*(Z 0-F 0))
  have tri' := abs_add_le (Z k-g k*Z 0) (g k*(Z 0-F 0))
  rw [abs_mul,abs_of_pos (gPos k)] at tri'
  rw [abs_sub_comm (F k)] at tri
  have closed : F k-g k*F 0 = F k-Z k+((Z k-g k*Z 0)+g k*(Z 0-F 0)) := by ring
  change |F k-g k*F 0| ≤ η
  rw [closed]
  have start := gap 0 (by simpa using hT)
  have hsmall := (le_div_iff₀ hn).mp (hcap.trans (min_le_right _ _))
  dsimp [N] at hsmall
  linarith only [tri,tri',gap k hk,(propagated k hk).trans prod,mul_le_mul_of_nonneg_left start (gPos k).le,hG,hsmall]

end EoS.R3.Action

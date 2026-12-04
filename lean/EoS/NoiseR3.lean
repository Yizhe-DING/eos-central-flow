module

public import EoS.NoiseR3Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace EoS.NoiseR3
open EoS.Delay

private theorem update (ε ν : ℝ) (ξ : ℕ → ℝ) (k : ℕ) :
    let a := path ε ν ξ k
    let b := path ε ν ξ (k+1)
    b.x = -(1+a.y+a.y^2)*a.x + ν*ξ k ∧
    b.y = a.y + ε - (1+2*a.y)*a.x^2/2 := by
  simp only [path, step_eq, and_self]

private theorem band_step {ε η x y : ℝ} (he : 0 < ε) (he' : ε ≤ 1/1048576)
    (hx : |x| ≤ 1/2) (hy : -(1/2) ≤ y) (hu : y ≤ -(1/4)+ε) (hd : |η| ≤ 1/32) :
    |-(1+y+y^2)*x+η| ≤ 1/2 ∧
    -(1/2) ≤ y+ε-(1+2*y)*x^2/2 ∧ y+ε-(1+2*y)*x^2/2 ≤ y+ε := by
  have hq : |1+y+y^2| ≤ 15/16 := by
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg (y+1/2)]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg
        (show y+1/8 ≤ 0 by linarith) (show 1+y-1/8 ≥ 0 by linarith)]
  have hs : x^2 ≤ 1/4 := by nlinarith only [sq_abs x, mul_self_le_mul_self (abs_nonneg x) hx]
  have hfeedback := mul_nonneg (show 0 ≤ 1+2*y by linarith) (sq_nonneg x)
  refine ⟨?_, ?_, by linarith⟩
  · have hh := abs_add_le (-(1+y+y^2)*x) η
    rw [abs_mul, abs_neg] at hh
    nlinarith only [hh, hd, mul_le_mul hq hx (abs_nonneg _) (by norm_num)]
  · nlinarith only [he, mul_nonneg (show 0 ≤ 1+2*y by linarith)
      (show 0 ≤ 1-x^2 by linarith)]

private theorem two_step {ε x y X Y η : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1/1048576) (hu : y ≤ -(1/4))
    (hl : -(1/2) ≤ y) (hY : -(1/2) ≤ Y)
    (hn : X = -(1+y+y^2)*x+η) (hv : Y = y+ε-(1+2*y)*x^2/2)
    (hd : 8*Real.sqrt ε ≤ |η|) :
    Y+ε-(1+2*Y)*X^2/2 ≤ -(1/4) := by
  have h0 := mul_nonneg (show 0 ≤ 1+2*y by linarith) (sq_nonneg x)
  have h1 := mul_nonneg (show 0 ≤ 1+2*Y by linarith) (sq_nonneg X)
  by_cases h : y ≤ -(1/4) - 2*ε
  · linarith
  by_cases h' : Y ≤ -(1/4) - ε
  · linarith
  have hq : |1+y+y^2| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg (y+1/2)]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show y ≤ 0 by linarith)
        (show 0 ≤ 1+y by linarith)]
  have hab : |η| ≤ |X| + |x| := by
    have e : η = X + (1+y+y^2)*x := by linarith
    calc
      _ = |X + (1+y+y^2)*x| := by rw [← e]
      _ ≤ |X| + |(1+y+y^2)*x| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul]; linarith [mul_le_mul_of_nonneg_right hq (abs_nonneg x)]
  have hs : 32*ε ≤ X^2+x^2 := by
    have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 8*Real.sqrt ε) (hd.trans hab)
    nlinarith only [hsq, sq_abs X, sq_abs x, sq_nonneg (|X|-|x|),
      Real.sq_sqrt he.le]
  have hxterm := mul_nonneg (show 0 ≤ 1+2*y-1/3 by linarith) (sq_nonneg x)
  have hXterm := mul_nonneg (show 0 ≤ 1+2*Y-1/3 by linarith) (sq_nonneg X)
  nlinarith

theorem trapping : TrappingStatement := by
  intro ε he he' ξ hξ
  let ν := 16 * Real.sqrt ε
  let p := path ε ν ξ
  have hδ : Real.sqrt ε ≤ 1/1024 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num; linarith
  have hd (k : ℕ) : 8*Real.sqrt ε ≤ |ν*ξ k| ∧ |ν*ξ k| ≤ 1/32 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ ν by dsimp [ν]; positivity)]
    have hl := mul_le_mul_of_nonneg_left (hξ k).1 (Real.sqrt_nonneg ε)
    have hu := mul_le_mul_of_nonneg_left (hξ k).2 (Real.sqrt_nonneg ε)
    dsimp [ν]; constructor <;> linarith
  have adv (k : ℕ) (hx : |(p k).x| ≤ 1/2) (hl : -(1/2) ≤ (p k).y)
      (hu : (p k).y ≤ -(1/4)+ε) :
      |(p (k+1)).x| ≤ 1/2 ∧ -(1/2) ≤ (p (k+1)).y ∧ (p (k+1)).y ≤ (p k).y+ε := by
    obtain ⟨ex,ey⟩ := update ε ν ξ k
    change (p (k+1)).x = _ at ex
    change (p (k+1)).y = _ at ey
    rw [ex,ey]
    exact band_step he he' hx hl hu (hd k).2
  have even (n : ℕ) : |(p (2*n)).x| ≤ 1/2 ∧
      -(1/2) ≤ (p (2*n)).y ∧ (p (2*n)).y ≤ -(1/4) := by
    induction n with
    | zero =>
      simp only [p, Nat.mul_zero, path]
      rw [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt ε / 8)]
      exact ⟨by linarith, by norm_num, le_rfl⟩
    | succ n ih =>
      let k := 2*n
      change |(p k).x| ≤ 1/2 ∧ _ at ih
      obtain ⟨hx,hl,hu⟩ := ih
      have hh := adv k hx hl (by linarith)
      have hh' := adv (k+1) hh.1 hh.2.1 (by linarith [hh.2.2])
      have ex := (update ε ν ξ k).1
      have ey := (update ε ν ξ k).2
      have ey' := (update ε ν ξ (k+1)).2
      rw [show 2*(n+1)=k+1+1 by dsimp [k]; omega]
      refine ⟨hh'.1, hh'.2.1, ?_⟩
      change (path ε ν ξ (k+1+1)).y ≤ _
      rw [ey']
      exact two_step he he' hu hl hh.2.1 ex ey (hd k).1
  intro k
  change -(1/2) ≤ (p k).y ∧ _
  have bound : -(1/2) ≤ (p k).y ∧ (p k).y ≤ -(1/4)+ε := by
    obtain ⟨hx,hl,hu⟩ := even (k/2)
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [show k=2*(k/2) by omega]
      exact ⟨hl, by linarith⟩
    · have h' := adv (2*(k/2)) hx hl (by linarith)
      rw [show k=2*(k/2)+1 by omega]
      exact ⟨h'.2.1,by linarith [h'.2.2]⟩
  refine ⟨bound.1,bound.2,?_⟩
  intro ht
  rw [(projected_path (by linarith : 0 ≤ (k:ℝ)*ε)).2.2.2 ht, sub_zero]
  change 1/8 ≤ |(p k).y|
  linarith [neg_abs_le (p k).y, bound.2]


theorem block_separation : BlockStatement := by
  intro N hN
  let ε : ℝ := 1/(2*N)
  change ∀ ξ : ℕ → ℝ, _ → ∃ k : ℕ, _ ∧ _ ∧ 1/8 ≤
    |(path ε (16*Real.sqrt ε) ξ k).y - projectedY ((k:ℝ)*ε)|
  intro ξ henergy
  let p := path ε (16*Real.sqrt ε) ξ
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have he : 0 < ε := by dsimp [ε]; positivity
  have hnorm : (N:ℝ)*ε = 1/2 := by dsimp [ε]; field_simp
  by_contra! h
  have small (k : ℕ) (hl : N ≤ k) (hu : k ≤ 2*N+1) : |(p k).y| < 1/8 := by
    have hh := h k hl hu
    have hl' : (N:ℝ) ≤ k := by exact_mod_cast hl
    have ht : 1/4 ≤ (k:ℝ)*ε := by linarith [mul_le_mul_of_nonneg_right hl' he.le]
    rwa [(projected_path (by linarith : 0 ≤ (k:ℝ)*ε)).2.2.2 ht, sub_zero] at hh
  have diss (k : ℕ) (hl : N ≤ k) (hu : k ≤ 2*N) :
      (p k).x^2 ≤ 4*(ε+(p k).y-(p (k+1)).y) := by
    have hsmall := (abs_lt.mp (small k hl (by omega))).1
    have hh := (update ε (16*Real.sqrt ε) ξ k).2
    change (p (k+1)).y = (p k).y + ε - (1+2*(p k).y)*(p k).x^2/2 at hh
    nlinarith only [hh, mul_nonneg (show 0 ≤ 1+4*(p k).y by linarith) (sq_nonneg (p k).x)]
  let F (k : ℕ) := 32*(p k).y + 8*(p (k+1)).y
  have inc (k : ℕ) (hl : N ≤ k) (hu : k < 2*N) :
      256*ε*(ξ k)^2 ≤ 40*ε+F k-F (k+1) := by
    let q := 1+(p k).y+(p k).y^2
    obtain ⟨hl',hu'⟩ := abs_lt.mp (small k hl (by omega))
    have hq : |q| ≤ 2 := by
      apply abs_le.mpr
      dsimp [q]; constructor
      · nlinarith [sq_nonneg ((p k).y+1/2)]
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show (p k).y-1/8 ≤ 0 by linarith)
          (show 0 ≤ (p k).y+1/8 by linarith)]
    have hx := (update ε (16*Real.sqrt ε) ξ k).1
    change (p (k+1)).x = -q*(p k).x + _ at hx
    have eq : 16*Real.sqrt ε*ξ k = (p (k+1)).x + q*(p k).x := by linarith
    have h1 := sq_nonneg ((p (k+1)).x-q*(p k).x)
    have hq2 : 0 ≤ 4-q^2 := by nlinarith only [mul_self_le_mul_self (abs_nonneg q) hq, sq_abs q]
    have h2 := mul_nonneg hq2 (sq_nonneg (p k).x)
    have eq' := congrArg (fun a : ℝ => a^2) eq
    rw [mul_pow,mul_pow,Real.sq_sqrt he.le] at eq'
    dsimp [F]
    nlinarith only [eq',h1,h2,diss k hl (by omega),diss (k+1) (by omega) (by omega)]
  have sum (m : ℕ) (hm : m ≤ N) : 256*ε*(∑ j ∈ Finset.range m, ξ (N+j)^2) ≤
      40*(m:ℝ)*ε+F N-F (N+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hi := inc (N+m) (by omega) (by omega)
      have hh := ih (by omega)
      rw [Finset.sum_range_succ, Nat.cast_succ, Nat.add_succ, mul_add]
      linarith
  have lo := mul_le_mul_of_nonneg_left henergy (show 0 ≤ 256*ε by positivity)
  have s := sum N le_rfl
  dsimp only [F] at s
  nlinarith only [lo,s,hnorm,(abs_lt.mp (small N le_rfl (by omega))).2,
    (abs_lt.mp (small (N+1) (by omega) (by omega))).2,
    (abs_lt.mp (small (N+N) (by omega) (by omega))).1,
    (abs_lt.mp (small (N+N+1) (by omega) (by omega))).1]

open Filter Topology

theorem logarithmic_scale : ScaleStatement := by
  let e (n : ℕ) : ℝ := 1 / (2 * (n+1:ℕ))
  have epos (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have elim : Tendsto e atTop (𝓝 0) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/2:ℝ)
    convert hh using 1
    · ext n; simp [e]; ring
    · norm_num
  have hright : Tendsto e atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨elim, Eventually.of_forall epos⟩
  have hlog := (tendsto_log_mul_rpow_nhdsGT_zero (r:=1) zero_lt_one).comp hright
  simp only [Function.comp_def, Real.rpow_one] at hlog
  have hh := (elim.const_mul (-Real.log 16)).sub (hlog.div_const 2)
  change Tendsto (fun n => e n * Real.log (1 / (16 * Real.sqrt (e n)))) atTop (𝓝 0)
  convert hh using 1
  · ext n
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul
      (by norm_num) (Real.sqrt_pos.mpr (epos n)).ne', Real.log_sqrt (epos n).le]
    ring
  · norm_num

theorem trapping_instance : (0:ℝ) < 1/1048576 ∧ (1/1048576:ℝ) ≤ 1/1048576 ∧
    (∀ k : ℕ, (1/2:ℝ) ≤ |(fun _ : ℕ => (1:ℝ)) k| ∧ |(fun _ : ℕ => (1:ℝ)) k| ≤ 2) := by
  norm_num

theorem block_instance (N : ℕ) : (N:ℝ)/2 ≤ ∑ j ∈ Finset.range N, (fun _ : ℕ => (1:ℝ)) (N+j)^2 := by
  simp

#print axioms trapping
#print axioms block_separation
#print axioms logarithmic_scale
end EoS.NoiseR3

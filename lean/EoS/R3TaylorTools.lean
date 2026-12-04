module

public import EoS.R3DifferentialStatement
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section
namespace EoS.R3.Action.Taylor

open Set Filter
open scoped ContDiff Topology

abbrev Tests := Fin 7 → ℝ
abbrev Param := ℝ × Tests

def path (s : ℝ) (p : Tests) : CircleState :=
  (p 0+s^2*p 4,p 1+s*p 3*p 2+s^2*p 5,p 2+s*p 3*drive (p 0) (p 1)+s^2*p 6)
def initial (p : Tests) : CircleState := (p 0,p 1,p 2)
def vel (s : ℝ) (p : Tests) : CircleState :=
  (2*s*p 4,p 3*p 2+2*s*p 5,p 3*drive (p 0) (p 1)+2*s*p 6)
def domain : Set Param := {y | 0 < y.2 0 ∧ 0 < (path y.1 y.2).1}

theorem domain_open : IsOpen domain := by
  change IsOpen ({y : Param | 0 < y.2 0} ∩ {y : Param | 0 < (path y.1 y.2).1})
  apply IsOpen.inter
  · exact isOpen_lt continuous_const (by fun_prop : Continuous (fun y : Param => y.2 0))
  · exact isOpen_lt continuous_const (by unfold path; fun_prop : Continuous (fun y : Param => (path y.1 y.2).1))

theorem path_zero (p : Tests) : path 0 p = initial p := by simp [path,initial]
theorem vel_zero (p : Tests) : vel 0 p = p 3 • phaseField (initial p) := by
  simp [vel,phaseField,initial,Prod.smul_mk,smul_eq_mul]

theorem path_deriv (s : ℝ) (p : Tests) : HasDerivAt (fun t => path t p) (vel s p) s := by
  let d := hasDerivAt_id s
  have B := (((d.pow 2).mul_const (p 4)).const_add (p 0))
  have L := ((((d.mul_const (p 3)).mul_const (p 2)).const_add (p 1)).add ((d.pow 2).mul_const (p 5)))
  have U := ((((d.mul_const (p 3)).mul_const (drive (p 0) (p 1))).const_add (p 2)).add ((d.pow 2).mul_const (p 6)))
  convert B.prodMk (L.prodMk U) using 1
  · rfl
  · dsimp [vel,d]
    congr 1 <;> congr 1 <;> ring

def jet (n : ℕ) (g : Param → ℝ) : Param → ℝ :=
  match n with
  | 0 => g
  | k+1 => fun y => fderiv ℝ (jet k g) y ((1:ℝ), (0:Tests))

theorem jet_smooth {g : Param → ℝ} (hg : ContDiffOn ℝ ∞ g domain) (n : ℕ) :
    ContDiffOn ℝ ∞ (jet n g) domain := by
  induction n with
  | zero => exact hg
  | succ k ih =>
    exact (ih.fderiv_of_isOpen domain_open (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem jet_deriv {g : Param → ℝ} (hg : ContDiffOn ℝ ∞ g domain) (k : ℕ) (s : ℝ) (p : Tests)
    (hs : (s,p) ∈ domain) :
    HasDerivAt (fun r => jet k g (r,p)) (jet (k+1) g (s,p)) s := by
  have hf := ((jet_smooth hg k).contDiffAt (domain_open.mem_nhds hs)).differentiableAt (by simp)
  have curve := (hasDerivAt_id s).prodMk (hasDerivAt_const s p)
  simpa only [jet, Function.comp_def, id_eq] using hf.hasFDerivAt.comp_hasDerivAt s curve

private theorem one_bound {f d : ℝ → ℝ} {M t : ℝ} (h0 : f 0=0)
    (ht : 0 ≤ t) (hd : ∀ s ∈ Icc 0 t, HasDerivAt f (d s) s)
    (bound : ∀ s ∈ Icc 0 t, |d s| ≤ M) :
    |f t| ≤ M*t := by
  have q := (convex_Icc 0 t).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hd s hs).differentiableAt)
    (fun s hs => by rw [(hd s hs).deriv,Real.norm_eq_abs]; exact bound s hs)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa [Real.norm_eq_abs,h0,abs_of_nonneg ht] using q

/-- Uniform Taylor bounds follow by bounding the top time derivative on
a compact cylinder, and integrating the bound back to time zero. -/
theorem flat_bound {g : Param → ℝ} (hg : ContDiffOn ℝ ∞ g domain)
    (n : ℕ) (B : ℝ) (hB : 1 ≤ B)
    (hflat : ∀ p : Tests, 0 < p 0 → ∀ j < n, jet j g (0,p) = 0) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t (p : Tests), 0 < t → t ≤ 1/L →
      1/2 ≤ p 0 → (∀ i, |p i| ≤ B) → |g (t,p)| ≤ L*t^n := by
  let S : Set Tests := (Icc (fun _ => -B) (fun _ => B)) ∩ {p | 1/2 ≤ p 0}
  let T := 1/(4*B)
  have hBp : 0 < B := by linarith
  have hTp : 0 < T := by dsimp [T]; positivity
  have hT1 : T ≤ 1 := by dsimp [T]; rw [div_le_one (by positivity)]; linarith
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_apply 0))
  have hcyl : IsCompact (Icc 0 T ×ˢ S) := isCompact_Icc.prod hc
  have inside {p : Tests} (hp : p ∈ S) {s : ℝ} (hs : s ∈ Icc 0 T) : (s,p) ∈ domain := by
    obtain ⟨⟨hl,hu⟩,hp0⟩ := hp
    have low := hl 4
    have hid : T*(4*B)=1 := by dsimp [T]; field_simp
    have hst := mul_le_mul_of_nonneg_right hs.2 (by positivity : 0 ≤ 4*B)
    have hss := mul_nonneg hs.1 (show 0 ≤ 1-s by linarith [hs.2])
    have bnd := mul_le_mul_of_nonneg_right (show s^2 ≤ s by nlinarith only [hss]) hBp.le
    change 0 < p 0 ∧ 0 < p 0+s^2*p 4
    change 1/2 ≤ p 0 at hp0
    have nonneg := mul_nonneg (sq_nonneg s) (show 0 ≤ p 4+B by linarith only [low])
    exact ⟨by linarith, by nlinarith only [hp0,hst,hid,bnd,nonneg]⟩
  have sub : Icc 0 T ×ˢ S ⊆ domain := fun _ h => inside h.2 h.1
  obtain ⟨M,hM⟩ := hcyl.bddAbove_image (((jet_smooth hg n).continuousOn.abs).mono sub)
  let L := max (4*B) M
  have hLB : 4*B ≤ L := le_max_left _ _
  have hLp : 0 < L := by linarith
  refine ⟨L,by linarith,?_⟩
  intro t p ht htL hp0 hpB
  have hp : p ∈ S := ⟨⟨fun i => (abs_le.mp (hpB i)).1,fun i => (abs_le.mp (hpB i)).2⟩,hp0⟩
  have htT : t ≤ T := htL.trans (one_div_le_one_div_of_le (by positivity) hLB)
  have desc (k j : ℕ) (hkj : j+k = n) (s : ℝ) (hs : s ∈ Icc 0 t) :
      |jet j g (s,p)| ≤ L*s^k := by
    induction k generalizing j s with
    | zero =>
      simp only [Nat.add_zero] at hkj
      subst j
      have hh := hM (Set.mem_image_of_mem (fun y => |jet n g y|)
        (show (s,p) ∈ Icc 0 T ×ˢ S from ⟨⟨hs.1,hs.2.trans htT⟩,hp⟩))
      simpa only [pow_zero,mul_one] using hh.trans (le_max_right (4*B) M)
    | succ k ih =>
      have hz := hflat p (by linarith) j (by omega)
      have hd (r : ℝ) (hr : r ∈ Icc 0 s) := jet_deriv hg j r p (inside hp ⟨hr.1,hr.2.trans (hs.2.trans htT)⟩)
      have hb (r : ℝ) (hr : r ∈ Icc 0 s) : |jet (j+1) g (r,p)| ≤ L*s^k :=
        (ih (j+1) (by omega) r ⟨hr.1,hr.2.trans hs.2⟩).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 k) hLp.le)
      simpa only [pow_succ, mul_assoc] using one_bound (f := fun r => jet j g (r,p)) hz hs.1 hd hb
  exact desc n 0 (by omega) t ⟨ht.le,le_rfl⟩

end EoS.R3.Action.Taylor

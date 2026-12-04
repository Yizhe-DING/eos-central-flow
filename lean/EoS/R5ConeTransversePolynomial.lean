module

public import EoS.R5ConeActionIteration
public import EoS.R3AreaDifferential

/- Goal: position, drift and long-window covariance for a true tilted
   polynomial gradient map. Progress: affine conjugacy and compact action
   comparison. Next: combine with full-horizon bounded-depth propagation. -/
@[expose] public section
noncomputable section
namespace EoS.R5.PolynomialCone
open R3.Action R4.Action Set
open scoped ContDiff

/-- The tilt has a freely prescribed Hessian D along the critical normal. -/
def potential (φ ψ D ε x y : ℝ) :=
  (2+y)*x^2/2 + φ*x^3 + ψ*x^4 + ε*(-y+D*x^2/2)

def trueStep (φ ψ D ε : ℝ) (p : Phase) : Phase :=
  (p.1-deriv (fun x => potential φ ψ D ε x p.2) p.1,
   p.2-deriv (fun y => potential φ ψ D ε p.1 y) p.2)

def normalize (D t : ℝ) (p : Phase) : Phase := (p.1/t,p.2/t+t*D)

theorem true_step_eq (φ ψ D ε : ℝ) (p : Phase) : trueStep φ ψ D ε p =
    (-p.1*(1+p.2+3*φ*p.1+4*ψ*p.1^2+ε*D),p.2+ε-p.1^2/2) := by
  let X := hasDerivAt_id p.1
  let Y := hasDerivAt_id p.2
  have Dx := (((((X.pow 2).const_mul (2+p.2)).div_const 2).add ((X.pow 3).const_mul φ)).add
    ((X.pow 4).const_mul ψ)).add (((((X.pow 2).const_mul D).div_const 2).const_add (-p.2)).const_mul ε)
  have Dy := (((((Y.const_add 2).mul_const (p.1^2)).div_const 2).add_const (φ*p.1^3)).add_const
    (ψ*p.1^4)).add ((Y.neg.add_const (D*p.1^2/2)).const_mul ε)
  have dx : HasDerivAt (fun x => potential φ ψ D ε x p.2) _ p.1 := Dx
  have dy : HasDerivAt (fun y => potential φ ψ D ε p.1 y) _ p.2 := Dy
  unfold trueStep
  rw [dx.deriv,dy.deriv]
  ext <;> dsimp <;> ring

/-- Exact, for every nonzero t. In particular no Taylor truncation in x is
    needed to remove the transverse Hessian from the discrete dynamics. -/
theorem normalized_step (φ ψ D : ℝ) {t : ℝ} (ht : t ≠ 0) (p : Phase) :
    normalize D t (trueStep φ ψ D (t^2) p) =
      scaled 0 0 (3*φ) (4*ψ) t (normalize D t p) := by
  rw [true_step_eq]
  ext <;> dsimp [normalize,scaled] <;> field_simp <;> ring

def physicalAction (t : ℝ) (p : Phase) := envF 1 (Real.log (|p.1|/t)) (p.2/t)

private theorem smooth_phase : ContDiff ℝ ∞ (fun p : Phase => envF 1 p.1 p.2) := by
  rw [← contDiffOn_univ]
  let F : Phase → CircleState := fun p => (1,p)
  have sm : ContDiffOn ℝ ∞ F univ := contDiffOn_const.prodMk contDiffOn_id
  have sub : MapsTo F univ positiveCylinder := fun _ _ => by change (0:ℝ) < 1; norm_num
  have comp : ContDiffOn ℝ ∞ (phaseArea ∘ F) univ := physical_differentials.1.comp sm sub
  simpa only [phaseArea,F,Function.comp_def] using comp

private def rectangle (R : ℝ) := Icc (-R) R ×ˢ Icc (-R) R

private theorem in_rectangle {R l u : ℝ} (hl : |l| ≤ R) (hu : |u| ≤ R) : (l,u) ∈ rectangle R :=
  ⟨abs_le.mp hl,abs_le.mp hu⟩

private theorem compact_phase (R : ℝ) : ∃ U L : ℝ, 1 ≤ U ∧ 0 ≤ L ∧
    (∀ p : Phase, p ∈ rectangle R → |envF 1 p.1 p.2| ≤ U) ∧
    ∀ l u v : ℝ, (l,u) ∈ rectangle R → (l,v) ∈ rectangle R →
      |envF 1 l u-envF 1 l v| ≤ L*|u-v| := by
  have hc : IsCompact (rectangle R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A,hA⟩ := hc.bddAbove_image smooth_phase.continuous.abs.continuousOn
  obtain ⟨K,hK⟩ := smooth_phase.contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_Icc (-R) R).prod (convex_Icc (-R) R)) hc
  refine ⟨max 1 A,K,le_max_left ..,K.coe_nonneg,fun p hp =>
    (hA (mem_image_of_mem _ hp)).trans (le_max_right ..),?_⟩
  intro l u v hu hv
  have h := hK.dist_le_mul (x:=(l,u)) hu (y:=(l,v)) hv
  simpa only [Real.dist_eq,Prod.dist_eq,dist_self,max_eq_right (abs_nonneg (u-v))] using h

/-- Bounded-depth physical tracking and physical action for the true Euclidean
    gradient map, at every step up to a fixed horizon. The rate is independent
    of the transverse Hessian D. -/
theorem true_drift_tracking (φ ψ D T B M : ℝ) (hT : 0 ≤ T) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E : ℝ, 0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M →
    ∀ p : Phase, |p.1| = Real.sqrt ε*Real.exp (-E) → |p.2| ≤ B*Real.sqrt ε →
    ∀ k : ℕ, (k:ℝ)*ε ≤ T →
      let z := (trueStep φ ψ D ε)^[k] p
      z.1 ≠ 0 ∧ |z.1|+|z.2| ≤ C*Real.sqrt ε ∧
      |physicalAction (Real.sqrt ε) z -
        Real.exp ((2*(1+8*ψ-18*φ^2))*((k:ℝ)*ε))*physicalAction (Real.sqrt ε) p| ≤ C*Real.sqrt ε := by
  let κ := 2*(1+8*ψ-18*φ^2)
  let G := Real.exp (|κ| *T)
  have gpos : 0 < G := Real.exp_pos _
  let R := M+B+|D|
  obtain ⟨U,_,hU,_,initial,_⟩ := compact_phase R
  obtain ⟨H,μ,hH,hμ,prop⟩ := polynomial_propagation 0 0 φ ψ T U hT hU
  have Gu : 0 ≤ G*U := mul_nonneg gpos.le (by linarith)
  obtain ⟨K,hK,box⟩ := area_coercive 1 (by norm_num) (G*U+H) (by linarith)
  obtain ⟨_,L,_,hL,_,lip⟩ := compact_phase (K+|D|)
  let P := Real.exp K+K+|D|
  let J := H+(1+G)*(L*|D|)
  have hP : 0 < P := by dsimp [P]; linarith [Real.exp_pos K,abs_nonneg D]
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨P+J,min μ 1,add_pos hP hJ,lt_min hμ zero_lt_one,?_⟩
  intro ε E he hμ' hE hem p hx hy
  let t := Real.sqrt ε
  have ht : 0 < t := Real.sqrt_pos.mpr he
  have t2 : t^2 = ε := Real.sq_sqrt he.le
  have t1 : t ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,(hμ'.trans (min_le_right ..)).trans (by norm_num)⟩
  let z (i : ℕ) := (trueStep φ ψ D ε)^[i] p
  let n (i : ℕ) := normalize D t (z i)
  have z0 : z 0 = p := rfl
  have next (i : ℕ) : n (i+1) = scaled 0 0 (3*φ) (4*ψ) t (n i) := by
    change normalize D t (_^[(i+1)] p) = _
    rw [Function.iterate_succ_apply']
    simpa only [t2] using normalized_step φ ψ D ht.ne' (z i)
  have x0 : |(n 0).1| = Real.exp (-E) := by
    change |p.1/t| = _
    rw [abs_div,abs_of_pos ht,hx]
    change t*Real.exp (-E)/t = _
    field_simp
  have off : |t*D| ≤ |D| := by
    rw [abs_mul,abs_of_pos ht]; simpa using mul_le_mul_of_nonneg_right t1 (abs_nonneg D)
  have u0 : |p.2/t| ≤ B := by rw [abs_div,abs_of_pos ht]; exact (div_le_iff₀ ht).mpr hy
  have n0 : |(n 0).2| ≤ B+|D| := (abs_add_le ..).trans (add_le_add u0 off)
  have ell0 : Real.log (n 0).1 = -E := by rw [←Real.log_abs,x0,Real.log_exp]
  have cap : |oscArea (n 0)| ≤ U := by
    apply initial (Real.log (n 0).1,(n 0).2) (in_rectangle ?_ ?_)
    · rw [ell0,abs_neg,abs_of_nonneg hE]; dsimp [R]; linarith [abs_nonneg D]
    · dsimp [R]; linarith
  have estimates := prop ε he (hμ'.trans (min_le_left ..)) n (abs_pos.mp (x0 ▸ Real.exp_pos _)) cap next
  have gain (k : ℕ) (hk : (k:ℝ)*ε ≤ T) : Real.exp (κ*((k:ℝ)*ε)) ≤ G :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self κ) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hk (abs_nonneg κ)))
  have bound (k : ℕ) (hk : (k:ℝ)*ε ≤ T) : (n k).1 ≠ 0 ∧
      |Real.log (n k).1| ≤ K ∧ |(n k).2| ≤ K := by
    obtain ⟨nz,err⟩ := estimates k hk
    norm_num only [zero_div,sub_zero] at err
    change |oscArea (n k)-Real.exp (κ*((k:ℝ)*ε))*oscArea (n 0)| ≤ H*t at err
    have ge := mul_le_mul (gain k hk) cap (abs_nonneg _) gpos.le
    have ev := mul_le_mul_of_nonneg_left (le_abs_self (oscArea (n 0))) (Real.exp_pos (κ*((k:ℝ)*ε))).le
    have total : oscArea (n k) ≤ G*U+H := by
      nlinarith only [(abs_le.mp err).2,ge,ev,mul_le_mul_of_nonneg_left t1 hH.le]
    exact ⟨nz,box 1 _ _ (by norm_num) (le_refl _) total⟩
  have comparison (k : ℕ) (hk : (k:ℝ)*ε ≤ T) :
      |physicalAction t (z k)-oscArea (n k)| ≤ (L*|D|)*t := by
    obtain ⟨_,hl,hu⟩ := bound k hk
    let ell := Real.log (n k).1
    have ell_eq : Real.log (|(z k).1|/t) = ell := by
      change _ = Real.log ((z k).1/t); rw [← Real.log_abs ((z k).1/t), abs_div,abs_of_pos ht]
    have shift : (z k).2/t = (n k).2 - t*D := by simp [n,normalize]
    have hu' : |(z k).2/t| ≤ K+|D| := by rw [shift]; exact (abs_sub ..).trans (add_le_add hu off)
    have hl' : |ell| ≤ K+|D| := hl.trans (le_add_of_nonneg_right (abs_nonneg _))
    have diff := lip ell ((z k).2/t) (n k).2 (in_rectangle hl' hu')
      (in_rectangle hl' (hu.trans (le_add_of_nonneg_right (abs_nonneg _))))
    change |envF 1 (Real.log (|(z k).1|/t)) ((z k).2/t)-envF 1 ell (n k).2| ≤ _
    rw [ell_eq]
    apply diff.trans_eq
    rw [shift,sub_sub_cancel_left,abs_neg,abs_mul,abs_of_pos ht]; ring
  intro k hk
  obtain ⟨nz,hl,hu⟩ := bound k hk
  have nz' : (z k).1 ≠ 0 := by intro hz; exact nz (by simp [n,normalize,hz])
  have absx : |(n k).1| ≤ Real.exp K := by
    rw [← Real.exp_log (abs_pos.mpr nz),Real.log_abs]
    exact Real.exp_le_exp.mpr (abs_le.mp hl).2
  have posx : |(z k).1| ≤ Real.exp K*t := by
    change |(z k).1/t| ≤ _ at absx
    rw [abs_div,abs_of_pos ht] at absx
    exact (div_le_iff₀ ht).mp absx
  have posy : |(z k).2| ≤ (K+|D|)*t := by
    apply (div_le_iff₀ ht).mp
    rw [← abs_of_pos ht,←abs_div]
    have eq : (z k).2/t = (n k).2-t*D := by simp [n,normalize]
    rw [eq]; exact (abs_sub ..).trans (add_le_add hu off)
  refine ⟨nz',?_,?_⟩
  · change |(z k).1|+|(z k).2| ≤ (P+J)*t
    dsimp [P]; nlinarith only [posx,posy,mul_nonneg hJ.le ht.le]
  · let gainK := Real.exp (κ*((k:ℝ)*ε))
    have err := (estimates k hk).2
    norm_num only [zero_div,sub_zero] at err
    have g0 := comparison 0 (by simpa using hT)
    have gk := comparison k hk
    have tri := abs_add_le (physicalAction t (z k)-oscArea (n k))
      ((oscArea (n k)-gainK*oscArea (n 0))+gainK*(oscArea (n 0)-physicalAction t p))
    have tri' := abs_add_le (oscArea (n k)-gainK*oscArea (n 0))
      (gainK*(oscArea (n 0)-physicalAction t p))
    rw [abs_mul,abs_of_pos (Real.exp_pos _),abs_sub_comm (oscArea (n 0))] at tri'
    have init := mul_le_mul (gain k hk) g0 (abs_nonneg _) gpos.le
    change |physicalAction t (z k)-gainK*physicalAction t p| ≤ (P+J)*t
    rw [show physicalAction t (z k)-gainK*physicalAction t p =
      physicalAction t (z k)-oscArea (n k)+
      ((oscArea (n k)-gainK*oscArea (n 0))+gainK*(oscArea (n 0)-physicalAction t p)) by ring]
    change |oscArea (n k)-gainK*oscArea (n 0)| ≤ H*t at err
    change gainK*|physicalAction t p-oscArea (n 0)| ≤ G*((L*|D|)*t) at init
    dsimp only [J]
    nlinarith only [gk,err,tri,tri',init,mul_nonneg hP.le ht.le]

/-- The window balance of the true unscaled normal displacement telescopes
    exactly, starting at an arbitrary iterate. -/
theorem normal_balance (φ ψ D ε : ℝ) (p : Phase) (k L : ℕ) :
    let z (i : ℕ) := (trueStep φ ψ D ε)^[i] p
    ∑ j ∈ Finset.range L, (z (k+j)).1^2 =
      2*((L:ℝ)*ε + (z k).2-(z (k+L)).2) := by
  intro z
  have step_y (i : ℕ) : (z (i+1)).2 = (z i).2+ε-(z i).1^2/2 := by
    change (_^[(i+1)] p).2 = _
    rw [Function.iterate_succ_apply',true_step_eq]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ,Nat.add_succ,step_y]
    ring

/-- The bound on every window is uniform in its start time. Here the actual
    footpoint displacement is x, and σ²=2. -/
theorem true_covariance (φ ψ D T B M : ℝ) (hT : 0 ≤ T) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ ε E : ℝ, 0 < ε → ε ≤ μ → 0 ≤ E → E ≤ M →
    ∀ p : Phase, |p.1| = Real.sqrt ε*Real.exp (-E) → |p.2| ≤ B*Real.sqrt ε →
    ∀ k L : ℕ, 0 < L → ((k+L : ℕ):ℝ)*ε ≤ T →
      let z (i : ℕ) := (trueStep φ ψ D ε)^[i] p
      |(∑ j ∈ Finset.range L, (z (k+j)).1^2)/((L:ℝ)*ε)-2| ≤ C/((L:ℝ)*Real.sqrt ε) := by
  obtain ⟨C,μ,hC,hμ,law⟩ := true_drift_tracking φ ψ D T B M hT hB hM
  refine ⟨4*C,μ,by positivity,hμ,?_⟩
  intro ε E he hμ' hE hem p hx hy k L hL hT' z
  have hk : (k:ℝ)*ε ≤ T := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right k L)) he.le).trans hT'
  have get (i : ℕ) (hi : (i:ℝ)*ε ≤ T) : |(z i).2| ≤ C*Real.sqrt ε := by
    have hb := (law ε E he hμ' hE hem p hx hy i hi).2.1
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hb
  have hyk := get k hk
  have hyL := get (k+L) hT'
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hs := Real.sqrt_pos.mpr he
  have hsum := normal_balance φ ψ D ε p k L
  change (∑ j ∈ Finset.range L, (z (k+j)).1^2) = _ at hsum
  rw [hsum]
  change |2*((L:ℝ)*ε + (z k).2-(z (k+L)).2)/((L:ℝ)*ε)-2| ≤ _
  rw [show 2*((L:ℝ)*ε + (z k).2-(z (k+L)).2)/((L:ℝ)*ε)-2 =
    2*((z k).2-(z (k+L)).2)/((L:ℝ)*ε) by field_simp; ring,
    abs_div,abs_of_pos (mul_pos hL' he),abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have bound := (abs_sub _ _).trans (add_le_add hyk hyL)
  calc
    _ ≤ 2*(C*Real.sqrt ε+C*Real.sqrt ε)/((L:ℝ)*ε) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by norm_num)) (by positivity)
    _ = _ := by field_simp; nlinarith [Real.sq_sqrt he.le]

#print axioms true_step_eq
#print axioms normalized_step
#print axioms true_drift_tracking
#print axioms normal_balance
#print axioms true_covariance
end EoS.R5.PolynomialCone

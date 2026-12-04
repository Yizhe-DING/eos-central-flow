module
public import EoS.R5ConeCriticalRay

/- Target: extract the order-three critical/stable coupling and the first
normal derivative of the tilt from the physical operator. Progress: compact
directional Taylor bounds. Next: substitute the slaved graph. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Critical
open Flat Flat.SharpStep Set
open scoped ContDiff
variable {m q : ℕ}

def dTest (f : Pt m q → ℝ) (p : (Pt m q × N q) × N q) :=
  fderiv ℝ (fun z => test f (p.1.1,z)) p.2 p.1.2

private theorem dtest_reg {f : Pt m q → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dTest f) := by
  let G (p : Pt m q × N q) := fderiv ℝ (fun z => test f (p.1,z)) p.2
  have smG : ContDiff ℝ ∞ G := by
    apply ContDiff.fderiv (m:=∞) (n:=∞) (f:=fun (p : Pt m q × N q) z => test f (p.1,z))
      (g:=Prod.snd) _ contDiff_snd (by simp)
    exact (test_smooth hf).comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact (smG.comp (contDiff_fst.fst.prodMk contDiff_snd)).clm_apply contDiff_fst.snd

private theorem stable_zero (D : Flat.Data m q) (y : Vec m) (hy : y ∈ D.openSet) (w : N q)
    (orth : inner ℝ (D.v y) w = 0) : dTest D.g (((y,D.v y),w),0) = 0 := by
  have sm : ContDiff ℝ ∞ (fun x => D.g (y,x)) := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  change dir (dir (fun x => D.g (y,x)) (D.v y)) w 0 = 0
  rw [commute sm,second_dir sm,← Spectrum.hessian_inner D y,Spectrum.hessian_eq D y,D.eig y hy,
    real_inner_smul_left,orth,mul_zero]

private theorem mixed_jet (D : Flat.Data m q) (y : Vec m) (w : N q) :
    fderiv ℝ (fun z => dTest D.g (((y,D.v y),w),z)) 0 (D.v y) = inner ℝ (cubicVector D y) w := by
  let g := fun x => D.g (y,x)
  let v := D.v y
  have sm : ContDiff ℝ ∞ g := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  change dir (dir (dir g v) w) v 0 = _
  rw [commute (smooth_dir sm v) w v,Flat.cubicVector,grad_pairing]
  rfl

/-- Stable displacement δ²w changes the critical gradient by exactly
δ³a·D³g[v,v,w] up to fourth order. Both rotating and crossing stable
eigenspaces are allowed. -/
theorem critical_stable (D : Flat.Data m q) {S : Set (Vec m)} (hs : IsCompact S)
    (sub : S ⊆ D.openSet) {A : ℝ} :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ y a w, 0 ≤ δ → δ ≤ 1 → y ∈ S → |a| ≤ A → ‖w‖ ≤ A →
      inner ℝ (D.v y) w = 0 →
      let u := (δ*a) • D.v y
      |test D.g ((y,D.v y),u+δ^2 • w)-test D.g ((y,D.v y),u)-
        δ^3*a*inner ℝ (cubicVector D y) w| ≤ C*δ^4 := by
  let K := S ×ˢ Metric.closedBall (0:N q) 1
  let U := Metric.closedBall (0:N q) A
  have hk : IsCompact K := hs.prod (isCompact_closedBall _ _)
  have hu : IsCompact U := isCompact_closedBall _ _
  obtain ⟨C,hC,linear⟩ := compact_linear (test_smooth D.smoothG) ((hk.prod hu).prod hu)
  obtain ⟨J,hJ,rate⟩ := compact_linear (dtest_reg D.smoothG)
    (((hk.prod hu).prod (isCompact_singleton (X:=N q) (x:=0))).prod hu)
  refine ⟨C+J,by linarith,?_⟩
  intro δ y a w hd h1 hy ha hw orth
  let v := D.v y
  let h := (y,v)
  let b := a • v
  let u := (δ*a) • v
  have unit : ‖v‖=1 := D.unit y (sub hy)
  have mem : h ∈ K := ⟨hy,by simp [Metric.mem_closedBall,h,unit]⟩
  have wb : w ∈ U := by simpa [U,Metric.mem_closedBall] using hw
  have nb : ‖b‖ ≤ A := by simpa [b,norm_smul,unit] using ha
  have ub : u ∈ U := by
    have ub' : ‖u‖ = δ*|a| := by simp [u,norm_smul,unit,abs_of_nonneg hd]
    have s := mul_le_mul h1 ha (abs_nonneg _) zero_le_one
    simpa [U,Metric.mem_closedBall,ub'] using s
  have tt : δ^2 ≤ 1 := pow_le_one₀ hd h1
  have e := linear (δ^2) h u w (sq_nonneg _) tt ⟨⟨mem,ub⟩,wb⟩
  have d := rate δ (h,w) 0 b hd h1 ⟨⟨⟨mem,wb⟩,by simp⟩,by simpa [U,Metric.mem_closedBall] using nb⟩
  let d0 := dTest D.g ((h,w),u)
  have leading : |d0-δ*a*inner ℝ (cubicVector D y) w| ≤ J*δ^2 := by
    change |dTest D.g ((h,w),0+δ • b) - dTest D.g ((h,w),0) -
      δ*fderiv ℝ (fun z => dTest D.g ((h,w),z)) 0 b| ≤ _ at d
    rw [zero_add,show δ • b = u by simp [b,u,smul_smul],
      show dTest D.g ((h,w),0)=0 from stable_zero D y (sub hy) w orth,sub_zero] at d
    dsimp only [b] at d
    rw [map_smul,smul_eq_mul,show fderiv ℝ (fun z => dTest D.g ((h,w),z)) 0 v =
      inner ℝ (cubicVector D y) w from mixed_jet D y w] at d
    simpa only [mul_assoc] using d
  let t1 := test D.g (h,u+δ^2 • w)
  let t0 := test D.g (h,u)
  let k := inner ℝ (cubicVector D y) w
  change |t1-t0-δ^3*a*k| ≤ _
  rw [show t1-t0-δ^3*a*k = (t1-t0-δ^2*d0)+δ^2*(d0-δ*a*k) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg δ)]
  exact (add_le_add e (mul_le_mul_of_nonneg_left leading (sq_nonneg δ))).trans (by ring_nf; exact le_rfl)

def tiltHess (D : Flat.Data m q) (y : Vec m) :=
  hess (fun z => D.h (y,z)) 0 (D.v y) (D.v y)

set_option maxHeartbeats 700000 in
/-- The tilt gradient needs one linear term along the critical direction.
The stable tilt corrections are quadratic before multiplication by ε. -/
theorem tilt_linear (D : Flat.Data m q) {S : Set (Vec m)} (hs : IsCompact S)
    (sub : S ⊆ D.openSet) {A : ℝ} :
    ∃ C : ℝ, 0 < C ∧ ∀ δ y a w, 0 ≤ δ → δ ≤ 1 → y ∈ S → |a| ≤ A → ‖w‖ ≤ A →
      let u := (δ*a) • D.v y+δ^2 • w
      |test D.h ((y,D.v y),u)-test D.h ((y,D.v y),0)-(δ*a)*tiltHess D y| ≤ C*δ^2 := by
  let K := S ×ˢ Metric.closedBall (0:N q) 1
  have hk : IsCompact K := hs.prod (isCompact_closedBall _ _)
  have zero := isCompact_singleton (X:=N q) (x:=0)
  obtain ⟨C,hC,linear⟩ := compact_linear (test_smooth D.smoothH)
    ((hk.prod zero).prod (isCompact_closedBall _ (2*A)))
  have ht := (dtest_reg D.smoothH).continuous.abs
  obtain ⟨J,hJ⟩ := ((hk.prod (isCompact_closedBall _ A)).prod zero).bddAbove_image ht.continuousOn
  let M := max 1 J
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨C+M,by positivity,?_⟩
  intro δ y a w hd h1 hy ha hw
  let v := D.v y
  let h := (y,v)
  let b := a • v+δ • w
  have unit : ‖v‖ = 1 := D.unit y (sub hy)
  have mem : h ∈ K := ⟨hy,by simp [h,Metric.mem_closedBall,unit]⟩
  have mm : ((h,w),(0:N q)) ∈ (K ×ˢ Metric.closedBall 0 A) ×ˢ ({0} : Set (N q)) :=
    ⟨⟨mem,by simpa [Metric.mem_closedBall] using hw⟩,rfl⟩
  have extra : |dTest D.h ((h,w),0)| ≤ M := (hJ (mem_image_of_mem _ mm)).trans (le_max_right ..)
  have bd : ‖b‖ ≤ 2*A := by
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd,unit,mul_one]
    nlinarith only [ha,mul_le_mul h1 hw (norm_nonneg _) zero_le_one]
  have bk : ((h,(0:N q)),b) ∈ (K ×ˢ ({0} : Set (N q))) ×ˢ Metric.closedBall 0 (2*A) :=
    ⟨⟨mem,rfl⟩,by simpa [Metric.mem_closedBall] using bd⟩
  have est := linear δ h 0 b hd h1 bk
  let L := fderiv ℝ (fun z => test D.h (h,z)) 0
  have val : L v = tiltHess D y := rfl
  have split : δ • b = (δ*a) • v+δ^2 • w := by simp [b,smul_add,smul_smul,pow_two]
  rw [zero_add,split] at est
  change |test D.h (h,(δ*a) • v+δ^2 • w)-test D.h (h,0)-δ*L b| ≤ _ at est
  change |test D.h (h,(δ*a) • v+δ^2 • w)-test D.h (h,0)-(δ*a)*tiltHess D y| ≤ _
  let u := test D.h (h,(δ*a) • v+δ^2 • w)-test D.h (h,0)
  have eqn : u-(δ*a)*tiltHess D y = (u-δ*L b) + δ^2*dTest D.h ((h,w),0) := by
    dsimp only [b]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,val]
    change _ = (u-δ*(a*tiltHess D y+δ*L w))+δ^2*L w
    ring
  change |u-(δ*a)*tiltHess D y| ≤ _
  rw [eqn]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg δ)]
  exact (add_le_add est (mul_le_mul_of_nonneg_left extra (sq_nonneg δ))).trans (by ring_nf; exact le_rfl)

#print axioms critical_stable
#print axioms tilt_linear
end EoS.R5.Cone.Critical

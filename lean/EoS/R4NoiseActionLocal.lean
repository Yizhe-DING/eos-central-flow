module

public import EoS.R4NoiseActionStatement
public import EoS.R4ActionDefect
public import EoS.R3AverageAlgebra
public import EoS.R3AreaCoercive

@[expose] public section
noncomputable section
namespace EoS.R4.NoisyAction
open EoS.R3.Action EoS.R4.Action Set Filter Topology
open scoped ContDiff

abbrev X := Action.Phase
def step (t : ℝ) (p : X) := scaled 2 0 0 0 t p
def smoothArea (R : CircleState → ℝ) (t : ℝ) (p : X) := oscArea p + t*correction R 0 p
def J (R : CircleState → ℝ) (t : ℝ) (p : X) :=
  (smoothArea R t p+smoothArea R t (step t p))/2

private theorem zero_J (R : CircleState → ℝ) (p : X) : J R 0 p=oscArea p := by
  simp [J,step,scaled,smoothArea,oscArea,frame,Real.log_neg_eq_log]

private theorem step_smooth : ContDiff ℝ ∞ (fun w : Param => step w.1 w.2) := by
  unfold step scaled; fun_prop

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem O_smooth {f : V → X} {U : Set V} (hf : ContDiffOn ℝ ∞ f U)
    (nz : ∀ w ∈ U, (f w).1 ≠ 0) : ContDiffOn ℝ ∞ (fun w => oscArea (f w)) U := by
  have frm : ContDiffOn ℝ ∞ (fun w => frame (f w)) U := contDiffOn_const.prodMk ((hf.fst.log nz).prodMk hf.snd)
  exact physical_differentials.1.comp frm (fun _ _ => frame_in _)

private theorem j_smooth {R : CircleState → ℝ} (sR : Taylor.Smooth R)
    {t : V → ℝ} {f : V → X} {U : Set V} (ht : ContDiffOn ℝ ∞ t U) (hf : ContDiffOn ℝ ∞ f U)
    (nz : ∀ w ∈ U, (f w).1 ≠ 0)
    (nz' : ∀ w ∈ U, (step (t w) (f w)).1 ≠ 0) : ContDiffOn ℝ ∞ (fun w => J R (t w) (f w)) U := by
  have base {f : V → X} (s : ContDiffOn ℝ ∞ f U) (nn : ∀ w ∈ U, (f w).1 ≠ 0) :
      ContDiffOn ℝ ∞ (fun w => smoothArea R (t w) (f w)) U := by
    have frm : ContDiffOn ℝ ∞ (fun w => frame (f w)) U := contDiffOn_const.prodMk ((s.fst.log nn).prodMk s.snd)
    have val := sR.comp frm (fun _ _ => frame_in _)
    have eq (w : V) : smoothArea R (t w) (f w)=oscArea (f w)+t w*R (frame (f w)) := by
      simp [smoothArea,correction]
    simp_rw [eq]
    exact (O_smooth s nn).add (ht.mul val)
  exact ((base hf nz).add (base (step_smooth.comp_contDiffOn (ht.prodMk hf)) nz')).div_const 2

private def symArg (v t : ℝ) (p : X) : Param := (t,update t v p)
private def safeNoise (w : ℝ × Param) := w.2 ∈ domain 2 0 0 0 ∧
  symArg w.1 w.2.1 w.2.2 ∈ domain 2 0 0 0 ∧ symArg (-w.1) w.2.1 w.2.2 ∈ domain 2 0 0 0

private theorem sym_smooth (sgn : ℝ) : ContDiff ℝ ∞ (fun w : ℝ × Param =>
    symArg (sgn*w.1) w.2.1 w.2.2) := by unfold symArg update scaled; fun_prop

private theorem open_noise : IsOpen {w | safeNoise w} := by
  have op := domain_open 2 0 0 0
  have u := op.preimage (sym_smooth 1).continuous
  have v := op.preimage (sym_smooth (-1)).continuous
  change IsOpen (Prod.snd ⁻¹' domain 2 0 0 0 ∩
    ((fun w : ℝ × Param => symArg w.1 w.2.1 w.2.2) ⁻¹' domain 2 0 0 0 ∩
    (fun w : ℝ × Param => symArg (-w.1) w.2.1 w.2.2) ⁻¹' domain 2 0 0 0))
  simpa only [one_mul,neg_one_mul] using (op.preimage continuous_snd).inter (u.inter v)

private theorem tilt_smooth (sgn : ℝ) : ContDiff ℝ ∞ (fun w : ℝ × Param =>
    update w.2.1 (sgn*w.1) w.2.2) := (sym_smooth sgn).snd

private theorem update_zero (t : ℝ) (p : X) : update t 0 p=step t p := by simp [update,step]

/-- At input points of a compact signed-amplitude tube, J differs from physical
area by O(t), one deterministic step changes J by O(t³), and one kick changes
J by O(v). The sum of the signed kick increments is O(v²). -/
theorem noise_local (K : Set X) (hk : IsCompact K) (hn : ∀ p ∈ K, p.1 ≠ 0) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ R : CircleState → ℝ, ∀ t p, 0 ≤ t → t ≤ 1/B → p ∈ K →
      |J R t p-oscArea p| ≤ B*t ∧
      |J R t (step t p)-J R t p| ≤ B*t^3 ∧
      ∀ v : ℝ, 0 ≤ v → v ≤ t →
        let plus := update t v p; let minus := update t (-v) p; let q := step t p
        plus.1 ≠ 0 ∧ minus.1 ≠ 0 ∧
        |J R t plus-oscArea plus| ≤ B*t ∧ |J R t minus-oscArea minus| ≤ B*t ∧
        |J R t plus-J R t q| ≤ B*v ∧ |J R t minus-J R t q| ≤ B*v ∧
        |(J R t plus-J R t q)+(J R t minus-J R t q)| ≤ B*v^2 := by
  obtain ⟨R,sR,hom⟩ := homological 1 2 0 0 0 0 one_ne_zero
  have zD (p : X) (hp : p ∈ K) : (0,p) ∈ domain 2 0 0 0 := domain_zero 2 0 0 0 p (hn p hp)
  have cflat (p : X) (hp : p ∈ K) (j : ℕ) (hj : j<3) := defect_flat 2 0 0 0 sR hom p (hn p hp) j hj
  obtain ⟨F,hF,defBound⟩ := compact_flat (domain_open 2 0 0 0) hk zD (defect_smooth 2 0 0 0 sR) 3
    (by intro p hp j hj; simpa using cflat p hp j hj)
  let zeroSafe : Set Param := {y | safeNoise (0,y)}
  have zopen : IsOpen zeroSafe := open_noise.preimage (continuous_const.prodMk continuous_id)
  have zs (p : X) (hp : p ∈ K) : (0,p) ∈ zeroSafe := by
    have h := hn p hp
    simp [zeroSafe,safeNoise,symArg,update,domain,scaled,pair,h]
  obtain ⟨D,hD,DB⟩ := compact_flat zopen hk zs (g:=fun _ => (0:ℝ)) contDiffOn_const 0 (by omega)
  let A : Set Param := Icc 0 (1/D) ×ˢ K
  have ac : IsCompact A := isCompact_Icc.prod hk
  have an (y : Param) (hy : y ∈ A) := (DB y.1 y.2 hy.1.1 hy.1.2 hy.2).1
  let V := {w : ℝ × Param | safeNoise w}
  let tilt (s : SignType) (w : ℝ × Param) : X := update w.2.1 ((s:ℝ)*w.1) w.2.2
  have nn (s : SignType) (w : ℝ × Param) (hw : w∈V) :
      (w.2.1,tilt s w) ∈ domain 2 0 0 0 := by
    cases s with
    | zero =>
      have nz (p : X) (nn : p.1 ≠ 0) : (step w.2.1 p).1 ≠ 0 := by
        have h : 0 < 1+w.2.1*p.2+(w.2.1)^2*p.2^2 := by nlinarith [sq_nonneg (w.2.1*p.2+1/2)]
        simp only [step,scaled,zero_mul,add_zero,div_self (by norm_num : (2:ℝ)≠0),one_mul]
        exact mul_ne_zero (neg_ne_zero.mpr nn) h.ne'
      have h := nz w.2.2 hw.1.1
      have hh : (w.2.1,step w.2.1 w.2.2)∈domain 2 0 0 0 := ⟨h,nz _ h,nz _ (nz _ h)⟩
      simpa [tilt,update_zero] using hh
    | neg => simpa [tilt,symArg] using hw.2.2
    | pos => simpa [tilt,symArg] using hw.2.1
  let j (s : SignType) (w : ℝ × Param) := J R w.2.1 (tilt s w)
  have js (s : SignType) : ContDiffOn ℝ ∞ (j s) V :=
    j_smooth sR contDiffOn_snd.fst (tilt_smooth s).contDiffOn
      (fun w hw => (nn s w hw).1) (fun w hw => (nn s w hw).2.1)
  let df (s : SignType) (w : ℝ × Param) := j s w-j 0 w
  have f0 (s : SignType) (y : Param) : df s (0,y)=0 := by simp [df,j,tilt]
  have bd (s : SignType) := compact_flat open_noise ac an ((js s).sub (js 0)) 1
    (fun p _ k hk => by
      obtain rfl : k=0 := by omega
      exact f0 s p)
  let both (w : ℝ × Param) := df 1 w+df (-1) w
  have bs : ContDiffOn ℝ ∞ both V := ((js 1).sub (js 0)).add ((js (-1)).sub (js 0))
  have symm (u : ℝ) (p : Param) : both (-u,p)=both (u,p) := by simp [both,df,j,tilt,add_comm]
  have flat (p : Param) (hp : p∈A) (k : ℕ) (hk : k<2) : timeJet k both (0,p)=0 := by
    interval_cases k
    · change df 1 (0,p)+df (-1) (0,p)=0; rw [f0,f0,add_zero]
    · have d := timeJet_deriv open_noise bs 0 0 p (an p hp)
      have neg := d.comp_of_eq (0:ℝ) (hasDerivAt_neg (0:ℝ)) (by simp)
      have Eq : (fun t => both (-t,p)) = fun t => both (t,p) := funext (fun t => symm t p)
      change HasDerivAt (fun t => both (-t,p)) (_ * -1) 0 at neg
      rw [Eq] at neg
      have := d.unique neg
      linarith
  obtain ⟨B,hB,bb⟩ := compact_flat open_noise ac an bs 2 flat
  obtain ⟨L,hL,pl⟩ := bd 1
  obtain ⟨N,hN,mi⟩ := bd (-1)
  let err (t : ℝ) (p : X) (m : ℝ) : ℝ := let q := update t (t*m) p; J R t q-oscArea q
  let W : Set (ℝ × (X × ℝ)) := {w | (w.1,update w.1 (w.1*w.2.2) w.2.1) ∈ domain 2 0 0 0}
  let f (w : ℝ × (X × ℝ)) := update w.1 (w.1*w.2.2) w.2.1
  have fs : ContDiff ℝ ∞ f := by unfold f update scaled; fun_prop
  have wo : IsOpen W := (domain_open 2 0 0 0).preimage (continuous_fst.prodMk fs.continuous)
  have we : ContDiffOn ℝ ∞ (fun w : ℝ × (X × ℝ) => err w.1 w.2.1 w.2.2) W :=
    (j_smooth (U:=W) sR contDiffOn_fst fs.contDiffOn (fun _ hw => hw.1) (fun _ hw => hw.2.1)).sub
      (O_smooth fs.contDiffOn (fun _ hw => hw.1))
  let K' : Set (X × ℝ) := K ×ˢ Icc (-1) 1
  have wz (p : X × ℝ) (hp : p∈K') : (0,p)∈W := by
    have h := hn _ hp.1; simp [W,domain,update,scaled,pair,h]
  obtain ⟨Y,hY,yy⟩ := compact_flat wo (hk.prod isCompact_Icc) wz we 1
    (by intro p _ k hk
        obtain rfl : k=0 := by omega
        exact sub_eq_zero.mpr (zero_J ..))
  have ji := j_smooth sR (V:=Param) (U:=domain 2 0 0 0) contDiffOn_fst contDiffOn_snd
    (fun _ h => h.1) (fun _ h => h.2.1)
  obtain ⟨Z,hZ,zz⟩ := compact_flat (domain_open 2 0 0 0) hk zD
    (ji.sub (O_smooth contDiffOn_snd (fun _ h => h.1))) 1
    (by intro p _ k hk
        obtain rfl : k=0 := by omega
        exact sub_eq_zero.mpr (zero_J ..))
  let big := max F (max D (max B (max L (max N (max Y Z)))))
  have leF : F ≤ big := le_max_left _ _
  have leD : D ≤ big := (le_max_left _ _).trans (le_max_right _ _)
  have leB : B ≤ big := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have leL : L ≤ big := by dsimp [big]; grind
  have leN : N ≤ big := by dsimp [big]; grind
  have leY : Y ≤ big := by dsimp [big]; grind
  have leZ : Z ≤ big := by dsimp [big]; grind
  refine ⟨big,hF.trans leF,R,?_⟩
  intro t p ht ht' hp
  have cap {S : ℝ} (hs : 1≤S) (le : S ≤ big) := ht'.trans (one_div_le_one_div_of_le (by linarith : 0<S) le)
  have start := (zz t p ht (cap hZ leZ) hp).2
  have det := (defBound t p ht (cap hF leF) hp).2
  have detId : J R t (step t p)-J R t p=defect 2 0 0 0 R (t,p)/2 := by
    simp only [J,smoothArea,defect,normalizedRate,step,pair]
    norm_num
    ring
  refine ⟨?_,?_,?_⟩
  · simpa only [pow_one] using start.trans (mul_le_mul_of_nonneg_right leZ (pow_nonneg ht 1))
  · rw [detId,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [det,mul_le_mul_of_nonneg_right leF (pow_nonneg ht 3),abs_nonneg (defect 2 0 0 0 R (t,p))]
  intro v hv hvt
  have ha : (t,p)∈A := ⟨⟨ht,cap hD leD⟩,hp⟩
  have plus := pl v (t,p) hv (hvt.trans (cap hL leL)) ha
  have minus := mi v (t,p) hv (hvt.trans (cap hN leN)) ha
  have both' := (bb v (t,p) hv (hvt.trans (cap hB leB)) ha).2
  have χ (u : ℝ) (hu : |u| ≤ t) : |J R t (update t u p)-oscArea (update t u p)| ≤ big*t := by
    by_cases zero : t=0
    · subst t; simp [zero_J]
    have tp : 0<t := lt_of_le_of_ne ht (Ne.symm zero)
    have mag : |u/t| ≤ 1 := by rw [abs_div,abs_of_pos tp,div_le_one tp]; exact hu
    have b := (yy t (p,u/t) ht (cap hY leY) (show (p,u/t)∈K' from ⟨hp,abs_le.mp mag⟩)).2
    have cancel : t*(u/t)=u := by field_simp
    simpa [err,cancel] using b.trans (mul_le_mul_of_nonneg_right leY (pow_nonneg ht 1))
  refine ⟨plus.1.2.1.1,minus.1.2.2.1,χ v (by rwa [abs_of_nonneg hv]),χ (-v) (by rwa [abs_neg,abs_of_nonneg hv]),?_,?_,?_⟩
  · simpa [df,j,tilt,update_zero] using plus.2.trans (mul_le_mul_of_nonneg_right leL (pow_nonneg hv 1))
  · simpa [df,j,tilt,update_zero] using minus.2.trans (mul_le_mul_of_nonneg_right leN (pow_nonneg hv 1))
  · simpa [both,df,j,tilt,update_zero] using both'.trans (mul_le_mul_of_nonneg_right leB (sq_nonneg v))

end EoS.R4.NoisyAction

module
public import EoS.R5FlatColdNormalForm

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Cold.NormalForm
open Real Set
open scoped ContDiff

private theorem update_multiplier {u t M m a V U d R E B : ℝ} (hM : 1 ≤ M)
    (hu : |u| ≤ 1/M) (hm : |m+1| ≤ 1) (ha : |a| ≤ M)
    (hR : |R| ≤ M) (hE : |E| ≤ M) (hB : |B| ≤ M)
    (Ueq : U = u+(-a/2)*u^2)
    (step : V-m*U = d*R+t*u*E+u^3*B-a/2*(m-2)*(m+1)*u^2) :
    ∃ A : ℝ, |u|/2 ≤ |U| ∧ |V-A*U| ≤ M*|d| ∧ |A-m| ≤ 4*M*(|t|+u^2+(m+1)^2) := by
  let L := 1-a*u/2
  have pm : 0 < M := by linarith
  have au : |a| * |u| ≤ 1 := by
    calc
      _ ≤ M*(1/M) := mul_le_mul ha hu (abs_nonneg _) pm.le
      _ = 1 := by field_simp
  have low : 1/2 ≤ L := by
    dsimp [L]
    nlinarith [le_abs_self (a*u),abs_mul a u]
  have pos : 0 < L := by linarith
  have eqU : U = u*L := by rw [Ueq]; dsimp [L]; ring
  let k := t*E+u^2*B-a/2*(m-2)*(m+1)*u
  refine ⟨m+k/L,?_,?_,?_⟩
  · rw [eqU,abs_mul,abs_of_pos pos]
    nlinarith [mul_le_mul_of_nonneg_left low (abs_nonneg u)]
  · have eqn : V-(m+k/L)*U = d*R := by
      rw [eqU] at step ⊢
      have cancel : k/L*(u*L) = u*k := by field_simp
      rw [add_mul,cancel]
      dsimp [k]
      linear_combination step
    rw [eqn,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hR (abs_nonneg _)
  · have mm : |m-2| ≤ 4 := abs_le.mpr ⟨by linarith [(abs_le.mp hm).1], by linarith [(abs_le.mp hm).2]⟩
    have bound : |k| ≤ 2*M*(|t|+u^2+(m+1)^2) := by
      have prod : |a/2*(m-2)*(m+1)*u| ≤ (M/2)*4*|m+1| * |u| := by
        simp only [abs_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        gcongr
      have base := (abs_sub _ _).trans (add_le_add (abs_add_le (t*E) (u^2*B)) prod)
      change |t*E+u^2*B-a/2*(m-2)*(m+1)*u| ≤ _
      apply base.trans
      simp only [abs_mul,abs_pow,sq_abs]
      have ab := sq_nonneg (|m+1|-|u|)
      rw [sub_sq,sq_abs,sq_abs] at ab
      nlinarith [mul_le_mul_of_nonneg_left hE (abs_nonneg t),
        mul_le_mul_of_nonneg_left hB (sq_nonneg u),mul_nonneg pm.le ab,
        mul_nonneg pm.le (sq_nonneg (m+1)),mul_nonneg pm.le (abs_nonneg t)]
    rw [add_sub_cancel_left,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    nlinarith [mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 4*M*(|t|+u^2+(m+1)^2))]

private theorem signed_quadratic_smooth {m : ℕ} (D : Data m 0)
    {G : Graph.Phase (Vec m) → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (quadratic (signed D G)) := by
  have up : ContDiff ℝ ∞ (update D G) := (ScalarGraph.gd_smooth D).comp
    (contDiff_snd.fst.prodMk (contDiff_snd.snd.prodMk
      (((hG.comp contDiff_snd).add contDiff_fst).smul contDiff_const)))
  let coord : Vec 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have sf : ContDiff ℝ ∞ (signed D G) := (coord.contDiff.comp up.snd).sub
    (hG.comp (contDiff_snd.fst.prodMk up.fst))
  exact (Division.quotient_smooth ((Division.quotient_smooth sf).comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))).comp (contDiff_const.prodMk contDiff_id)

theorem compact_multiplier {m : ℕ} (D : Data m 0) {G : Graph.Phase (Vec m) → ℝ}
    (hG : ContDiff ℝ ∞ G) (G0 : ∀ y, G (0,y)=0) {S : Set (Vec m)} (hs : IsCompact S)
    (ho : S ⊆ D.openSet) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ u t y, |u| ≤ 1/M → |t| ≤ 1 → y ∈ S → |D.s y-2| ≤ 1 →
      let p : Arg (Vec m) := (u,t,y)
      let F := signed D G
      let U := changeCoord F y u
      let V := changeCoord F (update D G p).1 (F p)
      ∃ A : ℝ, |u|/2 ≤ |U| ∧
        abs (V-A*U) ≤ M*abs (Graph.defect (ScalarGraph.Y D) (ScalarGraph.X D) G (t,y)) ∧
        |A-(1-D.s y)| ≤ 4*M*(|t|+u^2+(D.s y-2)^2) := by
  obtain ⟨R,E,B,sR,sE,sB,fac⟩ := actual_factorization D hG G0
  let K := Icc (-1:ℝ) 1 ×ˢ (Icc (-1:ℝ) 1 ×ˢ S)
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod hs)
  let bound (p : Arg (Vec m)) :=
    1+|quadratic (signed D G) p.2.2|+|R p|+|E p|+|B p|
  have cont : Continuous bound :=
    ((((continuous_const.add ((signed_quadratic_smooth D hG).continuous.comp continuous_snd.snd).abs).add
      sR.continuous.abs).add sE.continuous.abs).add sB.continuous.abs)
  obtain ⟨Z,hZ⟩ := hk.bddAbove_image cont.continuousOn
  let M := max 1 Z
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨M,hM,?_⟩
  intro u t y hu ht hy hg
  have u1 : |u| ≤ 1 := hu.trans (one_div_le_one_div_of_le zero_lt_one hM |>.trans_eq (by norm_num))
  let p : Arg (Vec m) := (u,t,y)
  have hp : p ∈ K := ⟨abs_le.mp u1,abs_le.mp ht,hy⟩
  have bd := (hZ (mem_image_of_mem bound hp)).trans (le_max_right 1 Z)
  dsimp only [bound] at bd
  have quadN := abs_nonneg (quadratic (signed D G) p.2.2)
  have Rn := abs_nonneg (R p)
  have En := abs_nonneg (E p)
  have Bn := abs_nonneg (B p)
  dsimp only
  have hm : |1-D.s y+1| ≤ 1 := by
    rwa [show 1-D.s y+1 = -(D.s y-2) by ring,abs_neg]
  have HH := update_multiplier (m := 1-D.s y) (a := quadratic (signed D G) y)
    (Ueq := rfl (a := changeCoord (signed D G) y u)) hM hu hm
    (by change |quadratic (signed D G) p.2.2| ≤ M; linarith)
    (show |R p| ≤ M by linarith) (show |E p| ≤ M by linarith) (show |B p| ≤ M by linarith)
    (fac u t y (ho hy))
  simpa only [show (1-D.s y+1)^2 = (D.s y-2)^2 by ring] using HH

/-- The logarithm of a multiplier near a flip is the sharpness offset
to first order, with an explicit bound for its error. -/
theorem flip_log {p A η : ℝ} (hp : |p| ≤ 1/4) (hη : η ≤ 1/4)
    (hA : |A-(-1-p)| ≤ η) : 1/2 ≤ |A| ∧ |log |A| - p| ≤ 4*p^2+2*η := by
  let z := -A-1
  have dz : |z-p| ≤ η := by
    rw [show z-p = -(A-(-1-p)) by dsimp [z]; ring,abs_neg]; exact hA
  have hz : |z| ≤ 1/2 := by
    have h := abs_add_le (z-p) p
    rw [sub_add_cancel] at h; linarith
  have yz : A = -(1+z) := by dsimp [z]; ring
  have pos : 0 < 1+z := by linarith [(abs_le.mp hz).1]
  rw [yz,abs_neg,abs_of_pos pos]
  refine ⟨by linarith [(abs_le.mp hz).1],?_⟩
  have r := abs_log_sub_add_sum_range_le (x := -z) (by rw [abs_neg]; linarith) 1
  norm_num [Finset.sum_range_succ] at r
  have r' : |log (1+z)-z| ≤ z^2/(1-|z|) := by
    convert r using 1
    congr 1; ring
  have rhs := (le_div_iff₀ (by linarith : 0 < 1-|z|)).mp r'
  have rbd : |log (1+z)-z| ≤ 2*z^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hz (abs_nonneg (log (1+z)-z))]
  have ebd : (z-p)^2 ≤ η/4 := by
    nlinarith [mul_le_mul dz (dz.trans hη) (abs_nonneg _) ((abs_nonneg _).trans dz),sq_abs (z-p)]
  have sum := abs_add_le (log (1+z)-z) (z-p)
  rw [sub_add_sub_cancel] at sum
  nlinarith [sq_nonneg (p-(z-p))]

/-- The order and actual GD graph are selected before the compact base and
the step size. Its first jet is the physical first-order center. Throughout
a cold-energy prefix the next signed amplitude remains nonzero and the log
phase increment is the sharpness offset with a quadratic remainder. -/
theorem actual_cold_log_step {m : ℕ} (D : Data m 0) (y₀ : Vec m) (inside : y₀ ∈ D.openSet) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball y₀ r ⊆ D.openSet ∧ ∀ C θ : ℝ, 0 ≤ C →
      ∃ (G : Graph.Phase (Vec m) → ℝ), ContDiff ℝ ∞ G ∧ (∀ y, G (0,y)=0) ∧
        (∀ y ∈ Metric.ball y₀ r, HasDerivAt (fun t => G (t,y)) (ScalarGraph.firstCenter D y) 0) ∧
        ∀ K : Set (Vec m), IsCompact K → K ⊆ Metric.ball y₀ r →
        ∃ L μ : ℝ, 0 < L ∧ 0 < μ ∧ ∀ ε E y u, 0 < ε → ε ≤ μ → y ∈ K →
          u ≠ 0 → |u| ≤ μ → |D.s y-2| ≤ μ → E ≤ θ*log (1/ε) →
          let F := signed D G
          let p : Arg (Vec m) := (u,ε,y)
          let U := changeCoord F y u
          let V := changeCoord F (update D G p).1 (F p)
          ε*abs (log (abs U/sqrt ε)) ≤ C*ε*(1+E) →
          V ≠ 0 ∧ abs (log (abs V/sqrt ε)-log (abs U/sqrt ε)-(D.s y-2)) ≤
            L*(ε+u^2+(D.s y-2)^2) := by
  obtain ⟨r,hr,inD,graphs⟩ := ScalarGraph.actual_graph D y₀ inside
  refine ⟨r,hr,inD,?_⟩
  intro C θ hC
  obtain ⟨N,_,safe⟩ := log_safe_order C θ hC
  obtain ⟨G,R,S,hG,hR,_,G0,fac⟩ := graphs (N+1) (by omega)
  refine ⟨G,hG,G0,fun y hy => (fac y hy).1,?_⟩
  intro K hk inball
  obtain ⟨M,hM,mul⟩ := compact_multiplier D hG G0 hk (inball.trans inD)
  obtain ⟨Z,hZ⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := 1) |>.prod hk).bddAbove_image
    hR.continuous.abs.continuousOn
  let A := M * max 1 Z
  have pm : 0 < M := by linarith
  have pa : 0 < A := mul_pos pm (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  obtain ⟨ν,hν,good⟩ := safe A pa.le
  let μ := min ν (1/(48*M))
  have μpos : 0 < μ := lt_min hν (by positivity)
  have μm : μ ≤ 1/(48*M) := min_le_right _ _
  have small : μ*(48*M) ≤ 1 := (le_div_iff₀ (by positivity)).mp μm
  have μ1 : μ ≤ 1/4 := by nlinarith [mul_le_mul_of_nonneg_left hM μpos.le]
  have μM : μ ≤ 1/M := (le_div_iff₀ pm).mpr (by nlinarith [mul_nonneg μpos.le pm.le])
  let L := 4*A*exp C+4+8*M
  refine ⟨L,μ,by dsimp [L]; positivity,μpos,?_⟩
  intro ε E y u hε hsmall hy hu huc hsc depth
  let F := signed D G
  let p : Arg (Vec m) := (u,ε,y)
  let U := changeCoord F y u
  let V := changeCoord F (update D G p).1 (F p)
  let a := D.s y-2
  let T := ε+u^2+a^2
  change ε*abs (log (abs U/sqrt ε)) ≤ C*ε*(1+E) → V ≠ 0 ∧ _ 
  intro hlog
  have e1 : ε ≤ 1 := by linarith
  have a1 : |a| ≤ 1/4 := hsc.trans μ1
  obtain ⟨m,cmp,err,mult⟩ := mul u ε y (huc.trans μM) (by simpa [abs_of_pos hε] using e1)
    hy (hsc.trans (by linarith))
  change |u|/2 ≤ |U| at cmp
  change abs (V-m*U) ≤ _ at err
  have Un : U ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity : 0 < |u|/2) cmp)
  have hp := (fac y (inball hy)).2 ε
  have rem : |R (ε,y)| ≤ max 1 Z :=
    (hZ (mem_image_of_mem _ (show (ε,y) ∈ Icc 0 1 ×ˢ K from ⟨⟨hε.le,e1⟩,hy⟩))).trans (le_max_right _ _)
  have defect : |V-m*U| ≤ A*ε^N := by
    rw [hp.1,abs_mul,abs_pow,abs_of_pos hε] at err
    have powStep : ε^(N+1+1) ≤ ε^N := pow_le_pow_of_le_one hε.le e1 (by omega)
    exact err.trans (by
      dsimp [A]
      calc
        M*(ε^(N+1+1)*|R (ε,y)|) ≤ M*(ε^N*max 1 Z) :=
          mul_le_mul_of_nonneg_left (mul_le_mul powStep rem (abs_nonneg _) (pow_nonneg hε.le N)) pm.le
        _ = _ := by ring)
  have sqsmall {x : ℝ} (h : |x| ≤ μ) : x^2 ≤ μ := by
    have step := mul_le_mul h (h.trans (by linarith : μ ≤ 1)) (abs_nonneg x) μpos.le
    nlinarith [sq_abs x]
  have η : 4*M*T ≤ 1/4 := by
    have t : T ≤ 3*μ := by dsimp [T]; linarith [sqsmall huc,sqsmall hsc]
    nlinarith [mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 4*M)]
  have near : |m-(-1-a)| ≤ 4*M*T := by
    simpa only [a,T,abs_of_pos hε,show -1-(D.s y-2) = 1-D.s y by ring] using mult
  obtain ⟨notSmall,logM⟩ := flip_log a1 η near
  obtain ⟨next,_,delta⟩ := good ε E U m V hε (hsmall.trans (min_le_left _ _)) Un notSmall depth hlog defect
  refine ⟨next,?_⟩
  change abs (log (abs V/sqrt ε)-log (abs U/sqrt ε)-a) ≤ L*T
  have tri := abs_add_le (log (abs V/sqrt ε)-log (abs U/sqrt ε)-log |m|) (log |m|-a)
  rw [sub_add_sub_cancel] at tri
  have e2 : ε^2 ≤ T := by dsimp [T]; nlinarith [mul_nonneg hε.le (sub_nonneg.mpr e1),sq_nonneg u,sq_nonneg a]
  have a2 : a^2 ≤ T := by dsimp [T]; nlinarith [sq_nonneg u]
  dsimp [L]
  nlinarith [mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 4*A*exp C)]
#print axioms compact_multiplier
#print axioms flip_log
#print axioms actual_cold_log_step
end EoS.R5.Flat.Cold.NormalForm

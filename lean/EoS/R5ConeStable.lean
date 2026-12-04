module
public import EoS.R5FlatCovarianceStable
public import EoS.R5FlatCovarianceTube
public import EoS.R5FlatScalarGraph

/- Target: invariance of the stable cone before an amplitude or chart exit.
   Progress: compare arbitrary corrected iterates with the true Cartesian
   step using the smooth spectral projector. Next: remove the amplitude exit
   through the action bootstrap. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Stable
open Flat Set Metric
open scoped ContDiff
variable {m q : ℕ}

private theorem raw_bound (D : Flat.Data m q) {K : Set (Vec m)} (hk : IsCompact K)
    (sub : K ⊆ D.openSet) {A : ℝ} (hA : 0 ≤ A) :
    ∃ L μ : ℝ, 0 < L ∧ 0 < μ ∧ ∀ δ y ξ, 0 ≤ δ → δ ≤ μ → y ∈ K → ‖ξ‖ ≤ A*δ →
    let z := Flat.gd D (δ^2) (y,ξ)
    ‖z.1-y‖ ≤ L*δ ∧ ‖z.2‖ ≤ L*δ := by
  let Q : Set (ℝ × Pt m q) := Icc (-1) 1 ×ˢ (K ×ˢ closedBall 0 1)
  have hc : IsCompact Q := isCompact_Icc.prod (hk.prod (isCompact_closedBall _ _))
  obtain ⟨L,lip⟩ : ∃ L, LipschitzOnWith L (fun p : ℝ × Pt m q => Flat.gd D p.1 p.2) Q := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    intro x _
    obtain ⟨L,V,hV,h⟩ := (((Flat.ScalarGraph.gd_smooth D).contDiffAt (x:=x)).of_le
      (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,h⟩
  let a := 1+A
  have ha : 0 < a := by dsimp [a]; linarith
  refine ⟨1+L*a,min 1 (1/a),by positivity,by positivity,?_⟩
  intro δ y ξ hp hsmall hy hx
  have h1 := (le_min_iff.mp hsmall).1
  have hd := (le_div_iff₀ ha).mp (le_min_iff.mp hsmall).2
  have h2 : δ^2 ≤ δ := by nlinarith [mul_nonneg hp (sub_nonneg.mpr h1)]
  have lξ : ‖ξ‖ ≤ 1 := by dsimp [a] at hd; nlinarith only [hd,hx,hp]
  have mem : (δ^2,y,ξ) ∈ Q := ⟨⟨by linarith [sq_nonneg δ],h2.trans h1⟩,hy,
    by simpa [mem_closedBall] using lξ⟩
  have zero : ((0:ℝ),y,(0:Vec (q+1))) ∈ Q := ⟨by constructor <;> norm_num,hy,by simp⟩
  have est := lip.norm_sub_le mem zero
  rw [Flat.ScalarGraph.gd_base D y (sub hy)] at est
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,norm_zero,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg δ),max_eq_right (norm_nonneg ξ)] at est
  have sr : max (δ^2) ‖ξ‖ ≤ a*δ := by
    dsimp [a]
    exact max_le (by nlinarith [mul_nonneg hA hp]) (by nlinarith only [hx,hp])
  have bound := est.trans (mul_le_mul_of_nonneg_left sr L.coe_nonneg)
  exact max_le_iff.mp (bound.trans (by nlinarith only [hp] : (L:ℝ)*(a*δ) ≤ (1+L*a)*δ))

private theorem projected_difference (D : Flat.Data m q) {K : Set (Vec m)} (sub : K ⊆ D.openSet)
    {P : NNReal} (lip : LipschitzOnWith P (Flat.Spectrum.topProjector D) K)
    {y z : Vec m} (hy : y ∈ K) (hz : z ∈ K) (u v : Vec (q+1)) :
    ‖Flat.perp D z v-Flat.perp D y u‖ ≤ 2*‖v-u‖ + P*‖z-y‖*‖u‖ := by
  let Q (b : Vec m) := Flat.Spectrum.topProjector D b
  have split : Flat.perp D z v-Flat.perp D y u =
      ((v-u)-Q z (v-u)) - (Q z-Q y) u := by
    change (v-Q z v)-(u-Q y u) = _
    rw [map_sub,sub_apply]; abel
  have vnorm : ‖Q z (v-u)‖ ≤ ‖v-u‖ := by
    change ‖inner ℝ (D.v z) (v-u) • D.v z‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,D.unit z (sub hz),mul_one]
    simpa [D.unit z (sub hz)] using abs_real_inner_le_norm (D.v z) (v-u)
  rw [split]
  calc
    _ ≤ (‖v-u‖+‖Q z (v-u)‖)+‖(Q z-Q y) u‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (‖v-u‖+‖v-u‖)+(P*‖z-y‖)*‖u‖ :=
      add_le_add (add_le_add le_rfl vnorm)
        (((Q z-Q y).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (lip.norm_sub_le hz hy) (norm_nonneg _)))
    _ = _ := by ring

/-- The constant in front of δ² depends on the amplitude and the compact
base set. It is independent of the cone aperture. This is what allows one to
choose the aperture before shrinking the step to control its perturbation.
The base coordinate can change by δ relative to the Cartesian tangent step. -/
theorem perturbed_one_step (D : Flat.Data m q) {K : Set (Vec m)} (hk : IsCompact K)
    (sub : K ⊆ D.openSet) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ y ξ (z : Pt m q), 0 ≤ δ → δ ≤ μ →
      y ∈ K → ‖ξ‖ ≤ A*δ →
      let raw := Flat.gd D (δ^2) (y,ξ)
      ‖z.1-raw.1‖ ≤ δ → ‖z.2-raw.2‖ ≤ δ^2 →
      z.1 ∈ D.openSet ∧ ‖Flat.perp D z.1 z.2‖ ≤
        (1-D.gap)*‖Flat.perp D y ξ‖+C*δ^2 := by
  obtain ⟨r,hr,inD⟩ := hk.exists_cthickening_subset_open D.isOpen sub
  let K' := cthickening r K
  obtain ⟨P,_,_,_,lip⟩ := Flat.Covariance.coefficient_bounds D (hk.cthickening (r:=r)) inD
  obtain ⟨C,s,hC,hs,stable⟩ := Flat.Covariance.compact_stable_step D hk sub
  obtain ⟨L,b,hL,hb,size⟩ := raw_bound D hk sub hA
  let a := 1+A
  have ha : 0 < a := by dsimp [a]; linarith
  let μ := min 1 (min b (min (s/(2*a)) (r/(1+L))))
  refine ⟨C*(1+A^2)+2+P*L,μ,by positivity,by dsimp [μ]; positivity,?_⟩
  intro δ y ξ z hp hμ hy hx
  let raw := Flat.gd D (δ^2) (y,ξ)
  dsimp only
  intro dy dx
  have ⟨h1,hb',hs',hr'⟩ := le_min_iff.mp hμ |>.imp_right le_min_iff.mp |>.imp_right
    (And.imp_right le_min_iff.mp)
  have ltS := (le_div_iff₀ (show 0<2*a by positivity)).mp hs'
  have radius := (le_div_iff₀ (show 0<1+L by positivity)).mp hr'
  have d2 : δ^2 ≤ δ := by nlinarith [mul_nonneg hp (sub_nonneg.mpr h1)]
  have de : δ^2 < s := by dsimp [a] at ltS; nlinarith only [d2,ltS,mul_nonneg hA hp,hs]
  have xe : ‖ξ‖ < s := by dsimp [a] at ltS; nlinarith only [ltS,hx,hp,hs]
  obtain ⟨rawy,rawx⟩ := size δ y ξ hp hb' hy hx
  have ys : raw.1 ∈ K' := mem_cthickening_of_dist_le raw.1 y r K hy
    (by rw [dist_eq_norm]; nlinarith only [rawy,radius,hp])
  have zs : z.1 ∈ K' := by
    apply mem_cthickening_of_dist_le z.1 y r K hy _
    rw [dist_eq_norm]
    have triangle := norm_add_le (z.1-raw.1) (raw.1-y)
    rw [sub_add_sub_cancel] at triangle
    nlinarith only [triangle,dy,rawy,radius]
  refine ⟨inD zs,?_⟩
  let u := Flat.perp D z.1 z.2
  let v := Flat.perp D raw.1 raw.2
  have dif := projected_difference D inD lip ys zs raw.2 z.2
  have x2 : ‖ξ‖^2 ≤ A^2*δ^2 := by simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hx 2
  have rbound := stable (δ^2) y ξ (sq_nonneg _) de hy xe
  have proj : (P:ℝ)*‖z.1-raw.1‖*‖raw.2‖ ≤ (P*δ)*(L*δ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left dy P.coe_nonneg) rawx (norm_nonneg _) (by positivity)
  have changev : ‖u-v‖ ≤ (2+P*L)*δ^2 := by
    apply dif.trans
    nlinarith only [dx,proj]
  have uv : ‖u‖ ≤ ‖u-v‖+‖v‖ := by simpa using norm_add_le (u-v) v
  apply uv.trans
  calc
    _ ≤ (2+P*L)*δ^2 + ((1-D.gap)*‖Flat.perp D y ξ‖ + C*(δ^2+‖ξ‖^2)) :=
      add_le_add changev rbound
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left x2 hC.le]

/-- At each step estimates are only needed when the input lies in the cone.
An upper bound on the scaled normal allows a cone aperture independent of
the constants that bound the perturbation on that aperture. -/
theorem stable_prefix (D : Flat.Data m q) {K : Set (Vec m)} (hk : IsCompact K)
    (sub : K ⊆ D.openSet) {A B : ℝ} (hA : 0 ≤ A) :
    ∃ H μ : ℝ, B ≤ H ∧ 0 < H ∧ 0 < μ ∧ ∀ δ (z : ℕ → Pt m q) n, 0 ≤ δ → δ ≤ μ →
      ‖Flat.perp D (z 0).1 (z 0).2‖ ≤ B*δ^2 →
      (∀ j < n, (z j).1 ∈ K ∧ ‖(z j).2‖ ≤ A*δ) →
      (∀ j < n, ‖Flat.perp D (z j).1 (z j).2‖ ≤
          H*(δ^2+(inner ℝ (D.v (z j).1) (z j).2)^2) →
        let raw := Flat.gd D (δ^2) (z j)
        ‖(z (j+1)).1-raw.1‖ ≤ δ ∧ ‖(z (j+1)).2-raw.2‖ ≤ δ^2) →
      ‖Flat.perp D (z n).1 (z n).2‖ ≤ H*δ^2 := by
  obtain ⟨C,μ,hC,hμ,step⟩ := perturbed_one_step D hk sub hA
  let H := max B (C/D.gap)
  have hH : 0 < H := (div_pos hC D.gap_pos).trans_le (le_max_right ..)
  have supply : C ≤ H*D.gap := (div_le_iff₀ D.gap_pos).mp (le_max_right ..)
  refine ⟨H,μ,le_max_left ..,hH,hμ,?_⟩
  intro δ z n hp he entry path close
  induction n with
  | zero => exact entry.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg δ))
  | succ k ih =>
    have prev := ih (fun j hj => path j (Nat.lt_succ_of_lt hj))
      (fun j hj => close j (Nat.lt_succ_of_lt hj))
    obtain ⟨mem,hx⟩ := path k (Nat.lt_succ_self _)
    have cone := prev.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg (inner ℝ (D.v (z k).1) (z k).2))) hH.le)
    obtain ⟨dy,dx⟩ := close k (Nat.lt_succ_self _) cone
    have est := (step δ (z k).1 (z k).2 (z (k+1)) hp he mem hx dy dx).2
    have contract := mul_le_mul_of_nonneg_left prev (sub_nonneg.mpr D.gap_le_one)
    exact est.trans (by nlinarith only [contract,mul_le_mul_of_nonneg_right supply (sq_nonneg δ)])

#print axioms perturbed_one_step
#print axioms stable_prefix
end EoS.R5.Cone.Stable

module
public import EoS.R5ConePair
public import EoS.R5FlatCovarianceTube

/- Goal: apply parity and both cone-slice derivatives uniformly along an
actual near-reflection. Progress: control both comparison segments in one
admissibility chart. Next: insert the true stable transient estimate. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone
open Flat (Vec Pt)
open Set Metric
open scoped ContDiff
variable {m q : ℕ}

private def complement (D : Flat.Data m q) (y : Vec m) :=
  ContinuousLinearMap.id ℝ (Vec (q+1))-Flat.Spectrum.topProjector D y

private theorem perp_norm_le (D : Flat.Data m q) {y : Vec m} (hy : y ∈ D.openSet) (u : Vec (q+1)) :
    ‖complement D y u‖ ≤ 2*‖u‖ := by
  change ‖u-inner ℝ (D.v y) u • D.v y‖ ≤ _
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,D.unit y hy,mul_one]
  linarith [show |inner ℝ (D.v y) u| ≤ ‖u‖ by simpa [D.unit y hy] using abs_real_inner_le_norm (D.v y) u]

/-- Every sufficiently short near-reflection segment is covered by one
chart and a fixed (potentially enlarged) aperture. The only term of
order below four is δ times its incoming stable mismatch. -/
theorem compact_split_pair (D : Flat.Data m q) {ρ : ℝ → Pt m q → Pt m q}
    (adm : SplitAdmissible D ρ) {S : Set (Vec m)} (hs : IsCompact S)
    (sub : S ⊆ D.openSet) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ y ξ b h, 0 ≤ δ → δ ≤ μ → y ∈ S →
      ‖ξ‖ ≤ A*δ → ‖Flat.perp D y ξ‖ ≤ A*δ^2 → ‖b‖ ≤ A*δ^2 → ‖h‖ ≤ A*δ^2 →
      ‖(ρ (δ^2) (y,ξ)).1+(ρ (δ^2) (y+b,flip D y ξ+h)).1‖ ≤
        C*(δ^4+δ*‖Flat.perp D y h‖) := by
  let P (U : Set (Vec m)) := ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ δ y ξ b h, 0 ≤ δ → δ ≤ μ → y ∈ U →
    ‖ξ‖ ≤ A*δ → ‖Flat.perp D y ξ‖ ≤ A*δ^2 → ‖b‖ ≤ A*δ^2 → ‖h‖ ≤ A*δ^2 →
    ‖(ρ (δ^2) (y,ξ)).1+(ρ (δ^2) (y+b,flip D y ξ+h)).1‖ ≤ C*(δ^4+δ*‖Flat.perp D y h‖)
  change P S
  refine hs.induction_on (p:=P) ?_ ?_ ?_ ?_
  · exact ⟨1,1,one_pos,one_pos,fun _ _ _ _ _ _ _ h => False.elim h⟩
  · rintro U V incl ⟨C,r,hC,hr,H⟩
    exact ⟨C,r,hC,hr,fun δ y ξ b h hd ht hy => H δ y ξ b h hd ht (incl hy)⟩
  · rintro U V ⟨C,r,hC,hr,H⟩ ⟨J,s,hJ,hs',G⟩
    refine ⟨max C J,min r s,hC.trans_le (le_max_left ..),lt_min hr hs',?_⟩
    intro δ y ξ b h hd ht hy nx wx nb nh
    have pos : 0 ≤ δ^4+δ*‖Flat.perp D y h‖ := by positivity
    rcases hy with hy|hy
    · exact (H δ y ξ b h hd (le_min_iff.mp ht).1 hy nx wx nb nh).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) pos)
    · exact (G δ y ξ b h hd (le_min_iff.mp ht).2 hy nx wx nb nh).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) pos)
  · intro o ho
    have sm := (Flat.Spectrum.topProjector_smooth D o (sub ho)).contDiffAt (D.isOpen.mem_nhds (sub ho))
    obtain ⟨J,W,wo,lip⟩ := (sm.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
    let K := 3*A+4*(J:ℝ)*A^2
    have hK : 0 ≤ K := by dsimp [K]; positivity
    obtain ⟨V,op,vo,inD,r,C,hr,hC,law⟩ := adm K hK o (sub ho)
    obtain ⟨d,hd0,ballSub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem wo (op.mem_nhds vo))
    let N := 1+4*A
    have hN : 0 < N := by dsimp [N]; linarith
    let L := C*(N^4+N^2*A+N^3*A+N)
    have hL : 0<L := by dsimp [L]; positivity
    refine ⟨ball o (d/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)),
      L,min 1 (min (r/N) ((d/2)/N)),hL,by positivity,?_⟩
    intro δ y ξ b h hd ht hy nx wx nb nh
    obtain ⟨d1,dt⟩ := le_min_iff.mp ht
    obtain ⟨dr,drad⟩ := le_min_iff.mp dt
    have rad := (le_div_iff₀ hN).mp drad
    have rδ := (le_div_iff₀ hN).mp dr
    have d2 : δ^2 ≤ δ := by nlinarith only [mul_le_mul_of_nonneg_right d1 hd]
    have nb1 : ‖b‖ ≤ A*δ := nb.trans (mul_le_mul_of_nonneg_left d2 hA)
    have nh1 : ‖h‖ ≤ A*δ := nh.trans (mul_le_mul_of_nonneg_left d2 hA)
    have inBall (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : y+t • b ∈ ball o d := by
      have tb : ‖t • b‖ ≤ A*δ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
        exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by simpa using nb1)
      have dy : dist (y+t • b) y = ‖t • b‖ := by simp [dist_eq_norm]
      change dist y o < d/2 at hy
      change dist (y+t • b) o < d
      have tr := dist_triangle (y+t • b) y o
      rw [dy] at tr
      dsimp [N] at rad
      linarith [mul_nonneg hA hd]
    have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := ballSub (inBall t ht)
    have yWV : y ∈ W ∩ V := by simpa using mem 0 (left_mem_Icc.mpr zero_le_one)
    let T := Flat.Spectrum.topProjector D
    let v := D.v y
    let w := Flat.perp D y ξ
    let x := inner ℝ v ξ
    have unit : ‖v‖=1 := D.unit y (inD yWV.2)
    have xp : |x| ≤ A*δ := (abs_real_inner_le_norm ..).trans (by simpa [unit] using nx)
    have nf : ‖flip D y ξ‖ ≤ 2*A*δ := by
      apply (norm_sub_le ..).trans
      rw [norm_smul,Real.norm_eq_abs,D.unit y (inD yWV.2),mul_one]
      linarith only [wx.trans (mul_le_mul_of_nonneg_left d2 hA),xp]
    have kill : complement D y v=0 := by change v-inner ℝ v v • v = 0; simp [unit]
    have pfl : complement D y (flip D y ξ)=w := by
      change complement D y (w-x • v) = w
      rw [map_sub,map_smul,kill,smul_zero,sub_zero]
      have orth : inner ℝ v w = 0 := by simp [w,Flat.perp,v,D.unit y (inD yWV.2),inner_sub_right,real_inner_smul_right]
      change w-inner ℝ v w • v = w
      rw [orth,zero_smul,sub_zero]
    let η (t : ℝ) := flip D y ξ+t • h
    have pathBounds (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        ‖η t‖ ≤ 3*A*δ ∧ ‖complement D y (η t)‖ ≤ 3*A*δ^2 := by
      have th (u : Vec (q+1)) : ‖t • u‖ ≤ ‖u‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
        simpa using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg u)
      refine ⟨(norm_add_le ..).trans (by linarith only [nf,(th h).trans nh1]),?_⟩
      change ‖complement D y (flip D y ξ+t • h)‖ ≤ _
      rw [map_add,map_smul,pfl]
      have ph := (th (complement D y h)).trans ((perp_norm_le D (inD yWV.2) h).trans
        (mul_le_mul_of_nonneg_left nh (by norm_num : (0:ℝ) ≤ 2)))
      exact (norm_add_le ..).trans (by linarith only [wx,ph])
    let u := flip D y ξ+h
    have endpoint : η 1 = u := by simp [η,u]
    obtain ⟨nu,pu⟩ := pathBounds 1 (right_mem_Icc.mpr zero_le_one)
    rw [endpoint] at nu pu
    have domain {z : Vec m} (hz : z ∈ V) {a : Vec (q+1)} (norm : ‖a‖ ≤ 3*A*δ)
        (perp : ‖complement D z a‖ ≤ K*δ^2) :
        InCone D K r (δ^2) z a ∧ scale D (δ^2) z a ≤ (N*δ)^2 := by
      have xb : |inner ℝ (D.v z) a| ≤ 3*A*δ := (abs_real_inner_le_norm ..).trans
        (by simpa [D.unit z (inD hz)] using norm)
      have ds := pow_le_pow_left₀ (abs_nonneg _) xb 2
      rw [sq_abs] at ds
      have scaled : δ^2 ≤ scale D (δ^2) z a := le_add_of_nonneg_right (sq_nonneg _)
      refine ⟨⟨norm.trans ?_,sq_nonneg _,d2.trans ?_,perp.trans (mul_le_mul_of_nonneg_left scaled hK)⟩,?_⟩
      · dsimp [N] at rδ; nlinarith only [rδ,hd,mul_nonneg hA hd]
      · dsimp [N] at rδ; nlinarith only [rδ,mul_nonneg hA hd]
      · dsimp [N,scale]
        nlinarith only [ds,mul_nonneg hA (sq_nonneg δ),mul_nonneg (sq_nonneg A) (sq_nonneg δ)]
    have k3 : 3*A ≤ K := le_add_of_nonneg_right (by positivity)
    obtain ⟨start,ss⟩ := domain yWV.2 (a:=ξ) (by nlinarith only [nx,mul_nonneg hA hd])
      (wx.trans (mul_le_mul_of_nonneg_right (by linarith : A ≤ K) (sq_nonneg δ)))
    have fiber (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := domain yWV.2 (pathBounds t ht).1
      ((pathBounds t ht).2.trans (mul_le_mul_of_nonneg_right k3 (sq_nonneg δ)))
    have base (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        let z := y+t • b
        z ∈ V ∧ InCone D K r (δ^2) z u ∧ scale D (δ^2) z u ≤ (N*δ)^2 := by
      intro z
      have mz : z ∈ W ∩ V := mem t ht
      have dy : ‖z-y‖ ≤ A*δ^2 := by
        simp only [z,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
        exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg b)).trans (by simpa using nb)
      have rot := ((T y-T z).le_opNorm u).trans (mul_le_mul (lip.norm_sub_le yWV.1 mz.1)
        nu (norm_nonneg _) (by positivity))
      rw [norm_sub_rev y z] at rot
      have er : ‖(T y-T z) u‖ ≤ 3*(J:ℝ)*A^2*δ^3 := by
        apply rot.trans
        nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dy J.coe_nonneg)
          (show 0 ≤ 3*A*δ by positivity)]
      have eqn : complement D z u = complement D y u+(T y-T z) u := by
        change u-T z u = (u-T y u)+(T y-T z) u
        rw [sub_apply]; abel
      apply And.intro mz.2 (domain mz.2 nu _)
      rw [eqn]
      apply (norm_add_le ..).trans
      dsimp only [K]
      have mono := mul_le_mul_of_nonneg_right d1 (show 0 ≤ 3*(J:ℝ)*A^2*δ^2 by positivity)
      nlinarith only [pu,er,mono,mul_nonneg (mul_nonneg J.coe_nonneg (sq_nonneg A)) (sq_nonneg δ)]
    have pair := pair_on_segments (inD yWV.2) yWV.2 hC.le (show 0 ≤ N*δ by positivity)
      (fun z hz e => law z hz e (δ^2)) start ss fiber base
    have hp : |inner ℝ (D.v y) h| ≤ A*δ^2 := (abs_real_inner_le_norm ..).trans
      (by simpa [D.unit y (inD yWV.2)] using nh)
    apply pair.trans
    have ds := mul_le_mul_of_nonneg_left hp (show 0 ≤ C*(N*δ)^2 by positivity)
    have bs := mul_le_mul_of_nonneg_left nb (show 0 ≤ C*(N*δ)^3 by positivity)
    have fifth := mul_le_mul_of_nonneg_right d1 (show 0 ≤ C*N^3*A*δ^4 by positivity)
    let p := ‖Flat.perp D y h‖
    have pos : 0 ≤ δ*p := mul_nonneg hd (norm_nonneg _)
    change _ ≤ L*(δ^4+δ*p)
    dsimp only [L]
    nlinarith only [ds,bs,fifth,mul_nonneg (mul_pos hC hN).le (pow_nonneg hd 4),
      mul_nonneg (show 0 ≤ C*(N^4+N^2*A+N^3*A) by positivity) pos]

#print axioms compact_split_pair
end EoS.R5.Cone

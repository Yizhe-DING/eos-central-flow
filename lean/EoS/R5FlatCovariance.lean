module
public import EoS.R5FlatCovariancePrefix
public import EoS.R5FlatWindow

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Covariance
open Set
variable {m q : ℕ}

private theorem projector_pairing (D : Data m q) {u w : Vec (q+1)} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (y v : Vec m) : |inner ℝ u (D.v y)*inner ℝ w (D.v y)-inner ℝ u (D.v v)*inner ℝ w (D.v v)| ≤
      ‖Spectrum.topProjector D y-Spectrum.topProjector D v‖ := by
  let P := Spectrum.topProjector D y-Spectrum.topProjector D v
  have ident : inner ℝ u (P w) = inner ℝ u (D.v y)*inner ℝ w (D.v y)-inner ℝ u (D.v v)*inner ℝ w (D.v v) := by
    simp only [P,sub_apply,Spectrum.topProjector_apply,inner_sub_right,real_inner_smul_right]
    rw [real_inner_comm (D.v y) w,real_inner_comm (D.v v) w]; ring
  rw [← ident]
  calc _ ≤ ‖u‖*‖P w‖ := abs_real_inner_le_norm ..
       _ ≤ ‖P w‖ := mul_le_of_le_one_left (norm_nonneg _) hu
       _ ≤ ‖P‖*‖w‖ := P.le_opNorm _
       _ ≤ ‖P‖ := mul_le_of_le_one_right (norm_nonneg _) hw

/-- The covariance law for the full physical orbit follows from the frozen
position and normal tracking theorem. The action-drift law is independent. -/
theorem of_bounded_tracking (track : TrackingBoundedStatement) : CovarianceStatement := by
  intro m q hm D T Y hT flow B M hB hM
  obtain ⟨U,h,μ,compactU,sub,refU,hp,hμ,μ₁,bounds⟩ := controlled_prefix_bounded track hm D hT flow hB hM
  obtain ⟨H,hs,hb,hd,hP⟩ := coefficient_bounds D compactU sub
  obtain ⟨V,c,hc,flowLip,slopePos⟩ := flow_bounds D hT flow
  let K := max (max h (2*(H:ℝ)*h)) ((H:ℝ)*(h+(V:ℝ)))
  have Kh : h ≤ K := (le_max_left ..).trans (le_max_left ..)
  have Ke : 2*(H:ℝ)*h ≤ K := (le_max_right ..).trans (le_max_left ..)
  have Kv : (H:ℝ)*(h+(V:ℝ)) ≤ K := le_max_right ..
  have Kp : 0 < K := hp.trans_le Kh
  let A := (K^3+4*K)/c
  have Ap : 0 < A := by dsimp [A]; positivity
  refine ⟨A+3*K^2+K^3,μ,by positivity,hμ,?_⟩
  intro ε E p he hsmall hE heM entry k L hL endTime u w hu hw
  let δ := Real.sqrt ε
  have hδ : 0 < δ := Real.sqrt_pos.mpr he
  have sq : δ^2 = ε := Real.sq_sqrt he.le
  have δ1 : δ ≤ 1 := Real.sqrt_le_one.mpr (hsmall.trans μ₁)
  let t (j : ℕ) := ((k+j:ℕ):ℝ)*ε
  let z (j : ℕ) := orbit D ε p (k+j)
  let y (j : ℕ) := (z j).1
  let ξ (j : ℕ) := (z j).2
  let v (j : ℕ) := D.v (y j)
  let x (j : ℕ) := inner ℝ (v j) (ξ j)
  have times (j : ℕ) (hj : j ≤ L) : t j ∈ Icc 0 T := by
    refine ⟨by dsimp [t]; positivity,?_⟩
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.add_le_add_left hj k) : ((k+j:ℕ):ℝ) ≤ (k+L:ℕ)) he.le).trans endTime
  have origin : t 0 ∈ Icc 0 T := times _ (Nat.zero_le _)
  let y₀ := Y (t 0)
  have y₀U : y₀ ∈ U := refU _ origin
  have facts (j : ℕ) (hj : j ≤ L) := bounds ε E p he hsmall hE heM entry (k+j) (times j hj).2
  have dist (j : ℕ) (hj : j ≤ L) : ‖y j-y₀‖ ≤ h*δ+(V:ℝ)*((L:ℝ)*ε) := by
    have Href := flowLip.norm_sub_le (times j hj) origin
    have dt : t j - t 0 = (j:ℝ)*ε := by simp [t,Nat.cast_add]; ring
    rw [Real.norm_eq_abs,dt,abs_of_nonneg (by positivity)] at Href
    calc
      _ = ‖(y j-Y (t j))+(Y (t j)-y₀)‖ := by congr 1; abel
      _ ≤ ‖y j-Y (t j)‖+‖Y (t j)-y₀‖ := norm_add_le ..
      _ ≤ h*δ+(V:ℝ)*(j*ε) := add_le_add (facts j hj).2.1 Href
      _ ≤ _ := by gcongr
  have varying {Z : Type} [NormedAddCommGroup Z] {f : Vec m → Z} (lip : LipschitzOnWith H f U)
      (j : ℕ) (hj : j ≤ L) : ‖f (y j)-f y₀‖ ≤ K*(δ+(L:ℝ)*δ^2) := by
    calc _ ≤ (H:ℝ)*‖y j-y₀‖ := lip.norm_sub_le (facts j hj).1 y₀U
         _ ≤ (H:ℝ)*(h*δ+(V:ℝ)*((L:ℝ)*ε)) := mul_le_mul_of_nonneg_left (dist j hj) H.coe_nonneg
         _ ≤ ((H:ℝ)*(h+V))*(δ+(L:ℝ)*δ^2) := by
           rw [sq]; nlinarith only [mul_nonneg (mul_nonneg H.coe_nonneg V.coe_nonneg) hδ.le,
             mul_nonneg (mul_nonneg H.coe_nonneg hp.le) (show 0 ≤ (L:ℝ)*ε by positivity)]
         _ ≤ _ := mul_le_mul_of_nonneg_right Kv (by positivity)
  have sharp (j : ℕ) (hj : j ≤ L) : |D.s (y j)-2| ≤ (H:ℝ)*(h*δ) := by
    have ld := hs.norm_sub_le (facts j hj).1 (refU _ (times j hj))
    rw [(flow _ (times j hj)).2.1,Real.norm_eq_abs] at ld
    exact ld.trans (mul_le_mul_of_nonneg_left (facts j hj).2.1 H.coe_nonneg)
  have hend : |D.s (y L)-D.s (y 0)| ≤ K*δ := by
    calc
      _ = |(D.s (y L)-2)-(D.s (y 0)-2)| := by congr 1; ring
      _ ≤ |D.s (y L)-2|+|D.s (y 0)-2| := abs_sub ..
      _ ≤ (H:ℝ)*(h*δ)+(H:ℝ)*(h*δ) := add_le_add (sharp _ le_rfl) (sharp _ (Nat.zero_le _))
      _ = (2*(H:ℝ)*h)*δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right Ke hδ.le
  have hx (j : ℕ) (hj : j < L) : |x j| ≤ K*δ := by
    have unit : ‖v j‖ = 1 := D.unit _ (sub (facts j hj.le).1)
    calc _ ≤ ‖v j‖*‖ξ j‖ := abs_real_inner_le_norm ..
         _ = ‖ξ j‖ := by rw [unit,one_mul]
         _ ≤ _ := (facts j hj.le).2.2.1.trans (mul_le_mul_of_nonneg_right Kh hδ.le)
  have hstep (j : ℕ) (hj : j < L) : |D.s (y (j+1))-D.s (y j)-
      (δ^2*b D (y j)-(slope D (y j))^2*(x j)^2/2)| ≤ K*δ^3 := by
    have eqn : D.s (y (j+1))-D.s (y j)-(δ^2*b D (y j)-(slope D (y j))^2*(x j)^2/2) =
        D.s (orbit D ε p (k+j+1)).1-D.s (y j)-ε*b D (y j)+(x j)^2*(slope D (y j))^2/2 := by
      rw [show y (j+1) = (orbit D ε p (k+j+1)).1 from rfl,sq]; ring
    rw [eqn]
    exact (facts j hj.le).2.2.2.2.trans (mul_le_mul_of_nonneg_right Kh (pow_nonneg hδ.le _))
  have scalar := Window.scalar_window hL hδ Kp.le hc (slopePos _ origin)
    (fun j => D.s (y j)) (fun j => b D (y j)) (fun j => (slope D (y j))^2) x hend hstep
    (fun j hj => by simpa only [Real.norm_eq_abs] using varying hb j hj.le)
    (fun j hj => by simpa only [Real.norm_eq_abs] using varying hd j hj.le) hx
  have hstable (j : ℕ) (hj : j < L) : ‖ξ j-x j • v j‖ ≤ K*δ^2 := by
    rw [sq]; exact (facts j hj.le).2.2.2.1.trans (mul_le_mul_of_nonneg_right Kh he.le)
  have axis (j : ℕ) (hj : j < L) : |inner ℝ u (v j)*inner ℝ w (v j)-
      inner ℝ u (D.v y₀)*inner ℝ w (D.v y₀)| ≤ K*(δ+(L:ℝ)*δ^2) :=
    (projector_pairing D hu hw (y j) y₀).trans (varying hP j hj.le)
  have moment := Window.bilinear_window (A:=A) (σ:=sigma2 D y₀) hL hδ δ1 Kp.le ξ v x (D.v y₀) u w
    (D.unit _ (sub y₀U)) hu hw (fun j hj => D.unit _ (sub (facts j hj.le).1)) hx hstable axis scalar
  rw [sq] at moment
  simpa only [y₀,t,Nat.add_zero,← mul_assoc] using moment

/-- Preserve the logarithmic-depth version of the implication. -/
theorem of_tracking (track : TrackingStatement) : CovarianceStatement :=
  of_bounded_tracking (bounded_of_tracking track)

#print axioms of_bounded_tracking
#print axioms of_tracking
end EoS.R5.Flat.Covariance

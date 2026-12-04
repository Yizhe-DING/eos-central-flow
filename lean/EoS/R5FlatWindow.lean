module

public import EoS.R5FlatStatement

public section
noncomputable section

namespace EoS.R5.Flat.Window

open Finset

/-- Finite Abel estimate in the scale δ=√ε. The reference coefficients b₀,d₀
can be evaluated on the reference flow, independently of the first GD point. -/
theorem scalar_window {L : ℕ} {δ K c b₀ d₀ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hK : 0 ≤ K) (hc : 0 < c) (hd₀ : c ≤ d₀)
    (s b d x : ℕ → ℝ)
    (hend : |s L-s 0| ≤ K*δ)
    (hstep : ∀ j < L, |s (j+1)-s j-(δ^2*b j-d j*(x j)^2/2)| ≤ K*δ^3)
    (hb : ∀ j < L, |b j-b₀| ≤ K*(δ+(L:ℝ)*δ^2))
    (hd : ∀ j < L, |d j-d₀| ≤ K*(δ+(L:ℝ)*δ^2))
    (hx : ∀ j < L, |x j| ≤ K*δ) :
    |(∑ j ∈ range L, (x j)^2)/((L:ℝ)*δ^2) - 2*b₀/d₀| ≤
      ((K^3+4*K)/c)*(δ+1/((L:ℝ)*δ)+(L:ℝ)*δ^2) := by
  let V := δ+(L:ℝ)*δ^2
  let P := (K^3+2*K)*δ^2*V + 2*K*δ^3
  let e (j : ℕ) := d₀*(x j)^2 - 2*δ^2*b₀ + 2*(s (j+1)-s j)
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  have hp := hc.trans_le hd₀
  have vpos : 0 ≤ V := by dsimp [V]; positivity
  have per (j : ℕ) (hj : j < L) : |e j| ≤ P := by
    let r := s (j+1)-s j-(δ^2*b j-d j*(x j)^2/2)
    have idn : e j = (d₀-d j)*(x j)^2 + (2*δ^2)*(b j-b₀)+2*r := by
      dsimp [e,r]; ring
    have qmax : (x j)^2 ≤ (K*δ)^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hx j hj)
    have first : |(d₀-d j)*(x j)^2| ≤ (K*V)*(K*δ)^2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (x j)),abs_sub_comm]
      exact mul_le_mul (hd j hj) qmax (sq_nonneg _) (mul_nonneg hK vpos)
    have second : |(2*δ^2)*(b j-b₀)| ≤ (2*δ^2)*(K*V) := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*δ^2)]
      exact mul_le_mul_of_nonneg_left (hb j hj) (by positivity)
    have third : |2*r| ≤ 2*(K*δ^3) := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact mul_le_mul_of_nonneg_left (hstep j hj) (by norm_num)
    rw [idn]
    calc _ ≤ (|(d₀-d j)*(x j)^2| + |(2*δ^2)*(b j-b₀)|) + |2*r| :=
          (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
         _ ≤ ((K*V)*(K*δ)^2 + (2*δ^2)*(K*V))+2*(K*δ^3) :=
           add_le_add (add_le_add first second) third
         _ = P := by dsimp [P]; ring
  have total : |∑ j ∈ range L, e j| ≤ (L:ℝ)*P := calc
    _ ≤ ∑ j ∈ range L, |e j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range L, P := sum_le_sum (fun j hj => per j (mem_range.mp hj))
    _ = _ := by simp
  have telescoping (n : ℕ) :
      ∑ j ∈ range n, e j = d₀*(∑ j ∈ range n, (x j)^2)-
        2*((n:ℝ)*δ^2)*b₀+2*(s n-s 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ,ih,Nat.cast_succ]; dsimp [e]; ring
  let X := ∑ j ∈ range L, (x j)^2
  let N := (L:ℝ)*δ^2
  have Npos : 0<N := by dsimp [N]; positivity
  have raw : |d₀*X-2*N*b₀| ≤ (L:ℝ)*P+2*K*δ := by
    have zz : d₀*X-2*N*b₀ = (∑ j ∈ range L, e j)-2*(s L-s 0) := by rw [telescoping]; ring
    rw [zz]
    have eb : |2*(s L-s 0)| ≤ 2*(K*δ) := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact mul_le_mul_of_nonneg_left hend (by norm_num)
    calc _ ≤ |∑ j ∈ range L, e j|+|2*(s L-s 0)| := abs_sub _ _
         _ ≤ _ := by linarith only [total,eb]
  let R := δ+1/((L:ℝ)*δ)+(L:ℝ)*δ^2
  have Rpos : 0 ≤ R := by dsimp [R]; positivity
  have scaled : |d₀*X-2*N*b₀|/N ≤ (K^3+4*K)*R := calc
    _ ≤ ((L:ℝ)*P+2*K*δ)/N := div_le_div_of_nonneg_right raw Npos.le
    _ = (K^3+2*K)*V+2*K*δ+2*K*(1/((L:ℝ)*δ)) := by
      dsimp [N,P]; field_simp
    _ ≤ (K^3+4*K)*R := by
      dsimp [R,V]
      nlinarith only [mul_nonneg (show 0≤K^3+2*K by positivity)
        (show 0≤1/((L:ℝ)*δ) by positivity),mul_nonneg (show 0≤2*K by positivity)
        (show 0≤(L:ℝ)*δ^2 by positivity)]
  change |X/N-2*b₀/d₀| ≤ ((K^3+4*K)/c)*R
  rw [show X/N-2*b₀/d₀ = ((d₀*X-2*N*b₀)/N)/d₀ by field_simp,
    abs_div,abs_div,abs_of_pos Npos,abs_of_pos hp]
  calc _ ≤ ((K^3+4*K)*R)/d₀ := div_le_div_of_nonneg_right scaled hp.le
       _ ≤ ((K^3+4*K)*R)/c := div_le_div_of_nonneg_left (by positivity) hc hd₀
       _ = _ := by ring


private theorem component_le {n : ℕ} {u : Vec n} (hu : ‖u‖ ≤ 1) (v : Vec n) :
    |inner ℝ u v| ≤ ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)

/-- Changing a vector by its small stable component changes its unnormalized
bilinear covariance by at most the perturbation times the sum of the two norms. -/
theorem bilinear_difference {n : ℕ} {u w : Vec n} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (a b : Vec n) :
    |inner ℝ u a*inner ℝ w a-inner ℝ u b*inner ℝ w b| ≤ ‖a-b‖*(‖a‖+‖b‖) := by
  have eqn : inner ℝ u a*inner ℝ w a-inner ℝ u b*inner ℝ w b =
      inner ℝ u (a-b)*inner ℝ w a+inner ℝ u b*inner ℝ w (a-b) := by
    simp only [inner_sub_right]; ring
  rw [eqn]
  calc _ ≤ |inner ℝ u (a-b)*inner ℝ w a|+|inner ℝ u b*inner ℝ w (a-b)| := abs_add_le .. 
       _ ≤ ‖a-b‖*‖a‖+‖b‖*‖a-b‖ := by
         simp only [abs_mul]
         exact add_le_add
           (mul_le_mul (component_le hu _) (component_le hw _) (abs_nonneg _) (norm_nonneg _))
           (mul_le_mul (component_le hu _) (component_le hw _) (abs_nonneg _) (norm_nonneg _))
       _ = _ := by ring

/-- Sign-independent passage from a scalar covariance to an ambient bilinear
observable. The projector bound is unchanged by independently flipping v j. -/
theorem bilinear_window {n L : ℕ} {δ K A σ : ℝ} (hL : 0 < L)
    (hδ : 0 < δ) (hsmall : δ ≤ 1) (hK : 0 ≤ K)
    (ξ v : ℕ → Vec n) (x : ℕ → ℝ) (v₀ u w : Vec n)
    (hv₀ : ‖v₀‖ = 1) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hv : ∀ j < L, ‖v j‖ = 1) (hx : ∀ j < L, |x j| ≤ K*δ)
    (stable : ∀ j < L, ‖ξ j - x j • v j‖ ≤ K*δ^2)
    (axis : ∀ j < L, |inner ℝ u (v j)*inner ℝ w (v j)-
       inner ℝ u v₀*inner ℝ w v₀| ≤ K*(δ+(L:ℝ)*δ^2))
    (scalar : |(∑ j ∈ range L, (x j)^2)/((L:ℝ)*δ^2)-σ| ≤
      A*(δ+1/((L:ℝ)*δ)+(L:ℝ)*δ^2)) :
    |(∑ j ∈ range L, inner ℝ u (ξ j)*inner ℝ w (ξ j))/((L:ℝ)*δ^2)-
        σ*(inner ℝ u v₀*inner ℝ w v₀)| ≤
      (A+3*K^2+K^3)*(δ+1/((L:ℝ)*δ)+(L:ℝ)*δ^2) := by
  let V := δ+(L:ℝ)*δ^2
  let R := δ+1/((L:ℝ)*δ)+(L:ℝ)*δ^2
  let M := (L:ℝ)*δ^2
  let P := inner ℝ u v₀*inner ℝ w v₀
  let obs (j : ℕ) := inner ℝ u (ξ j)*inner ℝ w (ξ j)
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  have hM : 0<M := by dsimp [M]; positivity
  have hV : 0≤V := by dsimp [V]; positivity
  have hP : |P| ≤ 1 := by
    dsimp [P]; rw [abs_mul]
    exact (mul_le_mul ((component_le hu _).trans_eq hv₀)
      ((component_le hw _).trans_eq hv₀) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have per (j : ℕ) (hj : j<L) :
      |obs j-(x j)^2*P| ≤ 3*K^2*δ^3+K^3*δ^2*V := by
    let a := x j • v j
    have na : ‖a‖ ≤ K*δ := by simpa [a,norm_smul,hv j hj] using hx j hj
    have rest : ‖ξ j-a‖ ≤ K*δ^2 := stable j hj
    have nb : ‖ξ j‖ ≤ 2*(K*δ) := by
      have hh := norm_add_le (ξ j-a) a
      rw [sub_add_cancel] at hh
      nlinarith only [hh,rest,na,mul_nonneg (mul_nonneg hK hδ.le) (sub_nonneg.mpr hsmall)]
    have diff := (bilinear_difference hu hw (ξ j) a).trans
      (mul_le_mul rest (add_le_add nb na) (by positivity) (by positivity))
    have ident : inner ℝ u a*inner ℝ w a = (x j)^2*(inner ℝ u (v j)*inner ℝ w (v j)) := by
      simp only [a,real_inner_smul_right]; ring
    rw [ident] at diff
    have qmax : (x j)^2 ≤ (K*δ)^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hx j hj)
    let Q := inner ℝ u (v j)*inner ℝ w (v j)
    have turn : |(x j)^2*(Q-P)| ≤ (K*δ)^2*(K*V) := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (x j))]
      exact mul_le_mul qmax (axis j hj) (abs_nonneg _) (sq_nonneg _)
    have eqn : obs j-(x j)^2*P = (obs j-(x j)^2*Q)+(x j)^2*(Q-P) := by ring
    rw [eqn]
    calc _ ≤ |obs j-(x j)^2*Q| + |(x j)^2*(Q-P)| := abs_add_le .. 
         _ ≤ (K*δ^2)*(2*(K*δ)+K*δ)+(K*δ)^2*(K*V) := add_le_add diff turn
         _ = _ := by ring
  let X := ∑ j ∈ range L, (x j)^2
  let O := ∑ j ∈ range L, obs j
  have raw : |O-X*P| ≤ (L:ℝ)*(3*K^2*δ^3+K^3*δ^2*V) := by
    have eqn : O-X*P = ∑ j ∈ range L, (obs j-(x j)^2*P) := by
      rw [sum_sub_distrib,←sum_mul]
    rw [eqn]
    calc _ ≤ ∑ j ∈ range L, |obs j-(x j)^2*P| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _j ∈ range L, (3*K^2*δ^3+K^3*δ^2*V) :=
           sum_le_sum (fun j hj => per j (mem_range.mp hj))
         _ = _ := by simp; ring
  have moment : |(O-X*P)/M| ≤ 3*K^2*δ+K^3*V := by
    rw [abs_div,abs_of_pos hM]
    calc _ ≤ ((L:ℝ)*(3*K^2*δ^3+K^3*δ^2*V))/M := div_le_div_of_nonneg_right raw hM.le
         _ = _ := by dsimp [M]; field_simp
  have amp : |(X/M-σ)*P| ≤ A*R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hP).trans scalar
  change |O/M-σ*P| ≤ (A+3*K^2+K^3)*R
  rw [show O/M-σ*P=(O-X*P)/M+(X/M-σ)*P by ring]
  calc _ ≤ |(O-X*P)/M|+|(X/M-σ)*P| := abs_add_le ..
       _ ≤ (3*K^2*δ+K^3*V)+A*R := add_le_add moment amp
       _ ≤ _ := by
         dsimp [R,V]
         nlinarith only [mul_nonneg (show 0≤3*K^2+K^3 by positivity)
           (show 0≤1/((L:ℝ)*δ) by positivity),mul_nonneg (show 0≤3*K^2 by positivity)
           (show 0≤(L:ℝ)*δ^2 by positivity)]

#print axioms scalar_window
#print axioms bilinear_difference
#print axioms bilinear_window

end EoS.R5.Flat.Window

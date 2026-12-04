module

public import EoS.R3Data

@[expose] public section
noncomputable section
namespace EoS.R3

open Set
open EoS.Sliding (Point)

theorem log_quadratic_remainder {w : ℝ} (hw : |w| ≤ 1) :
    |Real.log (1+w+w^2)-w-w^2/2| ≤ 4*|w|^3 := by
  let f (x : ℝ) := Real.log (1+x+x^2)-x-x^2/2
  have pos (x : ℝ) : 0 < 1+x+x^2 := by nlinarith [sq_nonneg (x+1/2)]
  have der (x : ℝ) : HasDerivAt f (-(2+x)*x^2/(1+x+x^2)) x := by
    have d := (((((hasDerivAt_id x).const_add 1).add ((hasDerivAt_id x).pow 2)).log
      (pos x).ne').sub (hasDerivAt_id x)).sub (((hasDerivAt_id x).pow 2).div_const 2)
    convert d using 1
    · rfl
    · dsimp; norm_num; field_simp [(pos x).ne']; ring
  have bound (x : ℝ) (hx : x ∈ Icc (-|w|) |w|) : ‖deriv f x‖ ≤ 4*w^2 := by
    rw [(der x).deriv,Real.norm_eq_abs,abs_div,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg x),
      abs_of_pos (pos x),div_le_iff₀ (pos x)]
    have hxa : |x| ≤ |w| := abs_le.mpr hx
    have hx2 := sq_le_sq' hx.1 hx.2
    rw [sq_abs] at hx2
    have ha : |2+x| ≤ 3 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg x), hx2,
      mul_nonneg (sq_nonneg w) (sq_nonneg (2*x+1))]
  have hh := (convex_Icc (-|w|) |w|).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (der x).differentiableAt) bound
    (show (0:ℝ) ∈ Icc (-|w|) |w| from ⟨by linarith [abs_nonneg w],abs_nonneg w⟩)
    (show w ∈ Icc (-|w|) |w| from ⟨neg_abs_le _,le_abs_self _⟩)
  simp [f,Real.norm_eq_abs] at hh
  nlinarith only [hh, congrArg (· * |w|) (sq_abs w)]

private theorem log_lower {w : ℝ} (hw : |w| ≤ 1) :
    w + w^2/2 - 4*|w|^3 ≤ Real.log (1+w+w^2) := by
  linarith only [(abs_le.mp (log_quadratic_remainder hw)).1]

theorem uniform_zero {n : ℕ} (f : ℝ × (Fin n → ℝ) → ℝ)
    (hf : Continuous f) (h0 : ∀ p, f (0,p) = 0) (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ t p, |t| < b → (∀ i, |p i| ≤ K) → f (t,p) < η := by
  let S : Set (Fin n → ℝ) := Icc (fun _ => -K) (fun _ => K)
  have hc : IsCompact S := isCompact_Icc
  have inc : ({0} : Set ℝ) ×ˢ S ⊆ f ⁻¹' Iio η := by
    rintro ⟨_,p⟩ ⟨(rfl : _ = 0),_⟩
    exact (h0 p).trans_lt hη
  obtain ⟨u,v,hu,_,h0u,hSv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton hc (isOpen_Iio.preimage hf) inc
  obtain ⟨b,hb,hbu⟩ := Metric.isOpen_iff.mp hu 0 (singleton_subset_iff.mp h0u)
  refine ⟨b,hb,fun t p ht hp => huv ⟨hbu ?_, hSv ?_⟩⟩
  · simpa [Metric.mem_ball, Real.dist_eq] using ht
  · exact ⟨fun i => (abs_le.mp (hp i)).1, fun i => (abs_le.mp (hp i)).2⟩

private def kinetic (ε X r a c : ℝ) :=
  r^2/2 + X/4 - a*r*(ε*c-X/2)/2 + a*r^3/6

/-- Here v=ε+x² and t²=v+r². The parameters (u,h,e,q) stand for
    (r/t,v/t²,ε/v,x²/v). Other entries give the local sharpness slope, moving
    tilt ratio, sharpness derivative and its secant slope. -/
private def normalized (t u h e q a c d s : ℝ) : ℝ × ℝ :=
  let v := t^2*h
  let m := a*u+t*(a*u)^2
  let D := a*(e*c-q/2)-a^2*t*u*q
  let J := e+t*u*(e*(d*c+a)-d*(1+2*a*t*u)*q/2)
  let c' := c+v*J
  let a' := a+s*(v*J)
  let u' := u+t*h*D
  let q' := q*(1+t*m)^2
  let Q := q*(2*m+t*m^2)
  let F := -a^2*u^2*q + q*(2*(a*u)^2+m^2)/4 - e*c*(a*u)^2/2 +
    h*D^2/2 - a/2*(h*D*(e*c-q'/2)-u*Q/2) +
    a*D*(3*u^2+3*t*u*h*D+t^2*h^2*D^2)/6 + 4*e*c*t*|a*u|^3
  let K := u'^2/2+h*q'/4-t*a*u'*h*(e*c-q'/2)/2+t*a*u'^3/6
  let V := t*(s*J*(-u'*h*(e*c-q'/2)/2+u'^3/6) - a'*u'*h*e*J/2)
  (v*J, c'*F+c*V-J*K+e*(u^2/2+h*q/4))

private def control (b : ℝ × (Fin 8 → ℝ)) :=
  let v := normalized b.1 (b.2 0) (b.2 1) (b.2 2) (b.2 3) (b.2 4)
    (b.2 5) (b.2 6) (b.2 7)
  |v.1| + |v.2|

private theorem control_continuous : Continuous control := by
  unfold control normalized
  fun_prop

private theorem control_zero (p : Fin 8 → ℝ) : control (0,p) = 0 := by
  simp only [control,normalized,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,
    zero_add,add_zero,one_pow,mul_one,abs_zero,abs_eq_zero]
  ring

set_option maxHeartbeats 2800000 in
private theorem normalized_identity (t u h e q a c d s : ℝ) (ht : 0 ≤ t) :
    let v := t^2*h
    let ε := v*e
    let X := v*q
    let r := t*u
    let w := a*r
    let X' := X*(1+w+w^2)^2
    let r' := r+a*(ε*c-X/2)-a^2*r*X
    let dz := ε+ε*(d*c+a)*r-d*r*(1+2*a*r)*X/2
    let c' := c+dz
    let a' := a+s*dz
    let n := normalized t u h e q a c d s
    n.1 = dz ∧
    c*kinetic ε X' r' a' c' - c'*kinetic ε X r a c -
      c*c'*ε*(w+w^2/2-4*|w|^3) =
        v*t^2*(n.2-e*(u^2/2+h*q/4)) := by
  intro v ε X r w X' r' dz c' a' n
  let m := a*u+t*(a*u)^2
  let D := a*(e*c-q/2)-a^2*t*u*q
  let J := e+t*u*(e*(d*c+a)-d*(1+2*a*t*u)*q/2)
  let q' := q*(1+t*m)^2
  let Q := q*(2*m+t*m^2)
  let u' := u+t*h*D
  have hz : dz = v*J := by dsimp [dz,J,ε,X,r]; ring
  have hm : 1+w+w^2 = 1+t*m := by dsimp [w,r,m]; ring
  have hx : X' = v*q' := by dsimp only [X',X,q']; rw [hm]; ring
  have hr : r' = t*u+v*D := by dsimp only [r',r,ε,X,D]; ring
  have hru : r' = t*u' := by rw [hr]; dsimp [v,u']; ring
  have hw : |w| = t*|a*u| := by
    rw [show w=t*(a*u) by dsimp [w,r]; ring,abs_mul,abs_of_nonneg ht]
  let F := -a^2*u^2*q + q*(2*(a*u)^2+m^2)/4 - e*c*(a*u)^2/2 +
    h*D^2/2 - a/2*(h*D*(e*c-q'/2)-u*Q/2) +
    a*D*(3*u^2+3*t*u*h*D+t^2*h^2*D^2)/6 + 4*e*c*t*|a*u|^3
  let K := u'^2/2+h*q'/4-t*a*u'*h*(e*c-q'/2)/2+t*a*u'^3/6
  let V := t*(s*J*(-u'*h*(e*c-q'/2)/2+u'^3/6) - a'*u'*h*e*J/2)
  have f : kinetic ε X' r' a c - kinetic ε X r a c - c*ε*(w+w^2/2-4*|w|^3)
      = v*t^2*F := by
    rw [hx,hr,hw]
    dsimp only [kinetic,F,ε,X,r,w,v,q',Q,m,D]
    ring
  have k : kinetic ε X' r' a c = t^2*K := by
    rw [hx,hru]; dsimp only [kinetic,K,ε,v]; ring
  have vari : kinetic ε X' r' a' c' - kinetic ε X' r' a c = v*t^2*V := by
    rw [hx,hru]; dsimp only [kinetic,V,a',c',ε]; rw [hz]; dsimp only [v]; ring
  have hn : n.2 = c'*F+c*V-J*K+e*(u^2/2+h*q/4) := by
    dsimp only [V,a',c']; rw [hz]; rfl
  refine ⟨hz.symm,?_⟩
  rw [hn]
  calc
    _ = c'*(kinetic ε X' r' a c - kinetic ε X r a c - c*ε*(w+w^2/2-4*|w|^3)) +
        c*(kinetic ε X' r' a' c'-kinetic ε X' r' a c) - dz*kinetic ε X' r' a c := by
          dsimp only [c']; ring
    _ = _ := by rw [f,vari,k,hz]; ring

theorem slope_secant {A : ℝ → ℝ} (hA : Good A) (z z' : ℝ) :
    ∃ s : ℝ, |s| ≤ 1 ∧ A z' = A z + s*(z'-z) := by
  by_cases he : z' = z
  · subst z'; exact ⟨0,by norm_num,by ring⟩
  have ha := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=A) (fun x _ => (hA.1.differentiable (by simp)).differentiableAt)
    (fun x _ => by simpa [Real.norm_eq_abs] using (hA.2 x).2.2)
    (Set.mem_univ z) (Set.mem_univ z')
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at ha
  have hp := sub_ne_zero.mpr he
  refine ⟨(A z'-A z)/(z'-z),?_,?_⟩
  · rw [abs_div,div_le_one (abs_pos.mpr hp)]; exact ha
  · field_simp; ring

set_option maxHeartbeats 1300000 in
/-- The compensated physical energy has arbitrarily small positive local drift
    relative to (ε+x²)(ε+x²+r²), uniformly over every compact slow-time interval. -/
theorem local_estimate : LocalEstimate := by
  intro A hA T hT η hη
  obtain ⟨b,hb,hbnd⟩ := uniform_zero control control_continuous control_zero (T+3)
    (show 0 < min (1/4) (η/4) by positivity)
  let ρ := min (1/16 : ℝ) (b/4)
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ' : ρ ≤ 1/16 := min_le_left _ _
  refine ⟨ρ,hρ,hρ',?_⟩
  intro ε he p hx hr hxρ hε hzlow hzhigh
  let v := ε+p.x^2
  let t := Real.sqrt (v+p.r^2)
  have hv : 0 < v := by dsimp [v]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have ht2 : t^2 = v+p.r^2 := Real.sq_sqrt (by positivity)
  let u := p.r/t
  let h := v/t^2
  let e := ε/v
  let q := p.x^2/v
  let a := A p.z
  let c := 1+p.z
  let d := deriv A p.z
  let p' := next A ε p
  let dz := ε+ε*(d*c+a)*p.r - d*p.r*(1+2*a*p.r)*p.x^2/2
  have hz : p'.z = p.z + dz := by dsimp [p',next,dz,d,c,a]; ring
  obtain ⟨s,hs,hsec⟩ := slope_secant hA p.z p'.z
  have ha' : A p'.z = a+s*dz := by rw [hsec,hz]; dsimp only [a]; ring
  have htρ : t ≤ 2*ρ := by
    have X := sq_le_sq' (abs_le.mp hxρ).1 (abs_le.mp hxρ).2
    have R := sq_le_sq' (abs_le.mp hr).1 (abs_le.mp hr).2
    dsimp only [v] at ht2
    apply (sq_le_sq₀ ht.le (by positivity : 0 ≤ 2*ρ)).mp
    nlinarith only [ht2,X,R,hε,sq_nonneg ρ]
  have hu : |u| ≤ 1 := by
    rw [abs_div,abs_of_pos ht,div_le_one ht]
    exact (sq_le_sq₀ (abs_nonneg _) ht.le).mp (by rw [sq_abs,ht2]; linarith)
  have hh : 0 ≤ h ∧ h ≤ 1 := ⟨by dsimp [h]; positivity,
    (div_le_one (sq_pos_of_pos ht)).mpr (by rw [ht2]; linarith [sq_nonneg p.r])⟩
  have hE : 0 ≤ e ∧ e ≤ 1 := ⟨by dsimp [e]; positivity,
    (div_le_one hv).mpr (by dsimp [v]; linarith [sq_nonneg p.x])⟩
  have hq : 0 ≤ q ∧ q ≤ 1 := ⟨by dsimp [q]; positivity,
    (div_le_one hv).mpr (by dsimp [v]; linarith)⟩
  have hc : 3/4 ≤ c := by dsimp [c]; linarith
  have hca : |c| ≤ T+3 := abs_le.mpr ⟨by linarith, by dsimp [c]; linarith⟩
  have ha : |a| ≤ 2 := abs_le.mpr ⟨by linarith [(hA.2 p.z).1], (hA.2 p.z).2.1⟩
  let params : Fin 8 → ℝ := ![u,h,e,q,a,c,d,s]
  have ball : ∀ i, |params i| ≤ T+3 := by
    intro i
    fin_cases i <;> simp [params,abs_of_nonneg hh.1,abs_of_nonneg hE.1,abs_of_nonneg hq.1] <;>
      linarith [hh.2,hE.2,hq.2,(hA.2 p.z).2.2]
  have bound := hbnd t params (by rw [abs_of_pos ht]; linarith [show ρ ≤ b/4 from min_le_right _ _]) ball
  let N := normalized t u h e q a c d s
  change |N.1| + |N.2| < min (1/4) (η/4) at bound
  have hsmall : |N.1| < 1/4 := by linarith [abs_nonneg N.2,min_le_left (1/4:ℝ) (η/4)]
  have hrem : N.2 ≤ η/4 := by linarith [abs_nonneg N.1,le_abs_self N.2,min_le_right (1/4:ℝ) (η/4)]
  have scalev : t^2*h=v := by dsimp [h]; field_simp
  have scaleu : t*u=p.r := by dsimp [u]; field_simp
  have scalee : v*e=ε := by dsimp [e]; field_simp
  have scaleq : v*q=p.x^2 := by dsimp [q]; field_simp
  have idn := normalized_identity t u h e q a c d s ht.le
  dsimp only at idn
  rw [scalev,scaleu,scalee,scaleq] at idn
  let w := a*p.r
  let c' := c+dz
  have hc' : 1+p'.z = c' := by rw [hz]; dsimp [c',c]; ring
  have nfirst : N.1=dz := idn.1
  have hcp : 1/2 ≤ c' := by rw [nfirst] at hsmall; dsimp [c']; linarith [(abs_lt.mp hsmall).1]
  have hcprod : 1/4 ≤ c*c' := by
    nlinarith only [mul_le_mul hc hcp (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : 0 ≤ c)]
  have hx' : p'.x^2 = p.x^2*(1+w+w^2)^2 := by dsimp [p',next,w,a]; ring
  have hr' : p'.r = p.r+a*(ε*c-p.x^2/2)-a^2*p.r*p.x^2 := by rfl
  have numer := idn.2
  change c * kinetic ε (p.x^2*(1+w+w^2)^2) _ (a+s*dz) c' -
    c'*kinetic ε (p.x^2) p.r a c - c*c'*ε*(w+w^2/2-4*|w|^3) =
      v*t^2*(N.2-e*(u^2/2+h*q/4)) at numer
  rw [← hx',← hr',← ha'] at numer
  have smallw : |w| ≤ 1 := by
    rw [show w=a*p.r by rfl,abs_mul]
    linarith [mul_le_mul ha hr (abs_nonneg p.r) (by norm_num : (0:ℝ) ≤ 2)]
  have fac : 0 < 1+w+w^2 := by nlinarith [sq_nonneg (w+1/2)]
  have logs : Real.log (p'.x^2/ε) = Real.log (p.x^2/ε)+2*Real.log (1+w+w^2) := by
    rw [hx',show p.x^2*(1+w+w^2)^2/ε=p.x^2/ε*(1+w+w^2)^2 by ring,
      Real.log_mul (by positivity) (by positivity),Real.log_pow]; norm_num
  have nbound : v*t^2*(N.2-e*(u^2/2+h*q/4)) ≤ v*t^2*(η*(c*c')) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [mul_nonneg hE.1 (show 0 ≤ u^2/2+h*q/4 by positivity),
      mul_le_mul_of_nonneg_left hcprod hη.le]
  change kinetic ε (p'.x^2) p'.r (A p'.z) (1+p'.z)/(1+p'.z) - ε/2*Real.log (p'.x^2/ε) ≤
    kinetic ε (p.x^2) p.r a c/c-ε/2*Real.log (p.x^2/ε) + η*v*(v+p.r^2)
  rw [hc',logs,← ht2]
  have hcc : 0 < c*c' := by linarith
  have clear (k' k L L' U : ℝ) :
      c*k'-c'*k-c*c'*ε*L' ≤ U*(c*c') →
      k'/c'-ε/2*(L+2*L') ≤ k/c-ε/2*L+U := by
    intro h
    apply (mul_le_mul_iff_left₀ hcc).mp
    have cl (k l : ℝ) : (k/c'-l)*(c*c')=c*k-l*(c*c') := by
      field_simp [show c' ≠ 0 by linarith]
    have cr (k l U : ℝ) : (k/c-l+U)*(c*c')=c'*k-l*(c*c')+U*(c*c') := by
      field_simp [show c ≠ 0 by linarith]
    rw [cl,cr]; linarith only [h]
  apply clear
  have hlog := mul_le_mul_of_nonneg_left (log_lower smallw) (show 0 ≤ c*c'*ε by positivity)
  linarith only [numer,nbound,hlog]

#print axioms local_estimate
end EoS.R3

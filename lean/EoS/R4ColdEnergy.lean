module

public import EoS.R4ColdJet
@[expose] public section
noncomputable section
namespace EoS.R4.Cold

open Set
open scoped ContDiff

def ratios (ε t x r z : ℝ) : Ratios := ![z,x/t,r/t,ε/(ε+x^2),x^2/(ε+x^2),(ε+x^2)/t^2]

theorem energy_step (D : Data) (shift ε t x r z : ℝ) (he : 0<ε) (ht : t≠0) (hx : x≠0)
    (hm : 0<mult D (t,ratios ε t x r z)) :
    let N := ε+x^2
    let p := ratios ε t x r z
    let q := gd D ε ⟨x,r,z⟩
    coldEnergy D shift ε q - coldEnergy D shift ε ⟨x,r,z⟩ =
      N*energyJet D (t,p)-ε*(beta D q.z-beta D z)*Real.log (|x|/Real.sqrt ε) := by
  dsimp only
  let N := ε+x^2
  have hn : 0<N := by dsimp [N]; positivity
  let p := ratios ε t x r z
  let q := gd D ε ⟨x,r,z⟩
  let R := rRate D (t,p)
  let m := mult D (t,p)
  have st := physical_step D ε t x r z he ht hn.ne'
  change q.x= -x*m ∧ q.r=r+N*R ∧ _ ∧ nextZ D (t,p)=q.z at st
  obtain ⟨sx,sr,_,sz⟩ := st
  have hm' : 0<m := hm
  have logq : Real.log (|q.x|/Real.sqrt ε)=Real.log (|x|/Real.sqrt ε)+Real.log m := by
    rw [sx, abs_mul,abs_neg,abs_of_pos hm', mul_div_right_comm,Real.log_mul (div_pos (abs_pos.mpr hx) (Real.sqrt_pos.mpr he)).ne' hm'.ne']
  have kx : t*p 1=x := by dsimp [p,ratios]; field_simp
  have kr : t*p 2=r := by dsimp [p,ratios]; field_simp
  have ze : p 0=z := rfl
  have qe : N*p 4=x^2 := by change N*(x^2/N)=x^2; field_simp
  have ee : N*p 3=ε := by change N*(ε/N)=ε; field_simp
  have nn : t^2*p 5=N := by change t^2*(N/t^2)=N; field_simp
  have m1 : t*multRate D (t,p)=m-1 := by dsimp [m,mult]; ring
  change coldEnergy D shift ε q - coldEnergy D shift ε ⟨x,r,z⟩ = N*energyJet D (t,p)-_
  simp only [coldEnergy]
  change q.r^2/2+q.x^2/4-ε*beta D q.z*Real.log (|q.x|/Real.sqrt ε)
    -cubic D q.z*q.x*(ε*beta D q.z-q.x^2/2)/2+shift*ε -
    (r^2/2+x^2/4-ε*beta D z*Real.log (|x|/Real.sqrt ε)-
      cubic D z*x*(ε*beta D z-x^2/2)/2+shift*ε)=_
  rw [logq,sr,sx]
  dsimp only [energyJet,g₀,g₁]
  rw [sz,m1,kr,kx,nn,ze]
  change _ = N*(r*R+N*R^2/2+p 4*(2*(m-1)+(m-1)^2)/4 -
    p 3*beta D q.z*Real.log m+x*(cubic D q.z*m*(p 3*beta D q.z-p 4*m^2/2)+cubic D z*(p 3*beta D z-p 4/2))/2)-ε*(beta D q.z-beta D z)*Real.log (|x|/Real.sqrt ε)
  linear_combination (norm := ring_nf) 
    (-(2*(m-1)+(m-1)^2)/4 + x*cubic D q.z*m^3/4 + x*cubic D z/4)*qe +
    (beta D q.z*Real.log m - x*(cubic D q.z*m*beta D q.z+cubic D z*beta D z)/2)*ee

/-- Uniform equivalence with the cold-seed scale even when x is exponentially
smaller than sqrt ε. K controls the frozen tilt parameter on a compact tube. -/
theorem energy_coercive (D : Data) (K ε : ℝ) (p : Point) (he : 0<ε) (hx : p.x≠0)
    (hK : 1≤K) (blo : 1/K≤beta D p.z) (bhi : beta D p.z≤K)
    (small : |cubic D p.z*p.x| ≤ 1/8) :
    ε+p.r^2+p.x^2+ε*|Real.log (|p.x|/Real.sqrt ε)| ≤
      16*K*coldEnergy D (16*(K+1)^2) ε p := by
  let b := beta D p.z
  let l := Real.log (|p.x|/Real.sqrt ε)
  have kp : 0<K := by linarith
  have bp : 0<b := (one_div_pos.mpr kp).trans_le blo
  have big := (div_le_iff₀ kp).mp blo
  have coeff : |cubic D p.z*p.x*(ε*b-p.x^2/2)/2| ≤ (ε*K+p.x^2/2)/16 := by
    have low := abs_sub (ε*b) (p.x^2/2)
    rw [abs_of_pos (mul_pos he bp),abs_of_nonneg (by positivity : 0 ≤ p.x^2/2)] at low
    have bK := mul_le_mul_of_nonneg_left bhi he.le
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
    change ε*b ≤ ε*K at bK
    have bound := mul_le_mul small (low.trans (add_le_add bK (le_refl _))) (abs_nonneg _) (by norm_num : (0:ℝ)≤1/8)
    linarith only [bound]
  let H := coldEnergy D (16*(K+1)^2) ε p
  have shape : H = p.r^2/2+p.x^2/4-ε*b*l-cubic D p.z*p.x*(ε*b-p.x^2/2)/2+16*(K+1)^2*ε := rfl
  have base : p.r^2/2+p.x^2/4-ε*b*l-(ε*K+p.x^2/2)/16+16*(K+1)^2*ε ≤ H := by
    rw [shape]; linarith only [(abs_le.mp coeff).2]
  have budget : ε*(K+3)^2 ≤ 16*(K+1)^2*ε-ε*K/16 := by
    nlinarith only [mul_nonneg he.le (sq_nonneg K),mul_nonneg he.le kp.le,he.le]
  by_cases pos : 0≤l
  · have sr := Real.sqrt_pos.mpr he
    have expL : Real.exp l=|p.x|/Real.sqrt ε := Real.exp_log (div_pos (abs_pos.mpr hx) sr)
    have leL : l≤|p.x|/Real.sqrt ε := by linarith only [expL,Real.add_one_le_exp l]
    have lag : ε*(K+1)*l ≤ p.x^2/8+2*(K+1)^2*ε := by
      have prod := (le_div_iff₀ sr).mp leL
      have mul := mul_le_mul_of_nonneg_right prod (show 0≤(K+1)*Real.sqrt ε by positivity)
      nlinarith only [mul,sq_nonneg (|p.x|-4*(K+1)*Real.sqrt ε),
        Real.sq_sqrt he.le,sq_abs p.x,
        congrArg (fun r : ℝ => (K+1)^2*r) (Real.sq_sqrt he.le),
        congrArg (fun r : ℝ => (K+1)*l*r) (Real.sq_sqrt he.le)]
    change _ ≤ 16*K*H
    change ε+p.r^2+p.x^2+ε*|l| ≤ _
    rw [abs_of_nonneg pos]
    have bl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bhi he.le) pos
    have sub : (ε+p.r^2+p.x^2+ε*l)/16 ≤ H := by
      nlinarith only [base,lag,bl,sq_nonneg p.r,sq_nonneg p.x,mul_nonneg he.le (sq_nonneg K),
        mul_nonneg he.le kp.le,he.le,mul_nonneg he.le pos]
    have hpos : 0≤H := (show 0≤(ε+p.r^2+p.x^2+ε*l)/16 by positivity).trans sub
    nlinarith only [sub,mul_le_mul_of_nonneg_right hK hpos]
  · have neg : l≤0 := le_of_lt (lt_of_not_ge pos)
    change ε+p.r^2+p.x^2+ε*|l| ≤ 16*K*H
    rw [abs_of_nonpos neg]
    have sub : (ε+p.r^2+p.x^2)/16+ε*b*(-l) ≤ H := by
      nlinarith only [base,budget,he.le,sq_nonneg p.r,sq_nonneg p.x,
        mul_nonneg he.le (sq_nonneg K),mul_nonneg he.le kp.le]
    have qpos : 0≤ε+p.r^2+p.x^2 := by positivity
    have ll := mul_le_mul_of_nonneg_right big (mul_nonneg he.le (neg_nonneg.mpr neg))
    nlinarith only [mul_le_mul_of_nonneg_left sub kp.le,mul_le_mul_of_nonneg_left hK qpos,ll,
      mul_nonneg (mul_nonneg he.le bp.le) (mul_nonneg kp.le (neg_nonneg.mpr neg))]

end EoS.R4.Cold

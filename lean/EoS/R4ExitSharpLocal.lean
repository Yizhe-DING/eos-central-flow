module

public import EoS.R4ExitSharpCompose
public import EoS.R4ExitSharpJet

@[expose] public section
noncomputable section
namespace EoS.R4.Exit

/-- Absorb the positive spike terms with opposite virial perturbations.
The only remaining drift penalty is proportional to the requested tolerance. -/
theorem band_of_estimates
    (local_error : ∀ j η : ℝ, 0<η → ∃ K R : ℝ, 1≤K ∧ 0<R ∧ ∀ ε q y Q Y : ℝ,
      0<ε → 0<q → |y|≤1/4 → |Y|≤1/4 → Q=q*(1+y+y^2)^2 → Y=y+(1+2*y)*(ε-q/2) →
      K*ε≤en ε q y → en ε q y≤R →
      |adjusted j ε Q Y-adjusted j ε q y-(4/3)*ε*en ε q y+j*(q^2+2*q*y^2-12*ε*y^2)|≤
        η*(q^2+q*y^2+ε*en ε q y))
    (adjusted_close : ∀ j τ : ℝ, 0<τ → ∃ R : ℝ, 0<R ∧ ∀ ε q y : ℝ,
      0<ε → 0<q → |y|≤1/4 → ε≤en ε q y → en ε q y≤R →
      |adjusted j ε q y-en ε q y|≤τ*en ε q y) : SharpBand := by
  intro h hp
  let d := min h 1
  have dp : 0<d := lt_min hp zero_lt_one
  have d1 : d≤1 := min_le_right _ _
  have dh : d≤h := min_le_left _ _
  let s := d/128
  let η := d/512
  let τ := d/16
  have ep : 0<η := by dsimp [η]; positivity
  have tp : 0<τ := by dsimp [τ]; positivity
  obtain ⟨K,P,hK,hP,e₁⟩ := local_error (-s) η ep
  obtain ⟨K',P',hK',hP',e₂⟩ := local_error s η ep
  obtain ⟨A,hA,cA⟩ := adjusted_close (-s) τ tp
  obtain ⟨B,hB,cB⟩ := adjusted_close s τ tp
  let N := max K K'
  let R := min (1/32768) (min (min P P') (min (A/2) (B/2)))
  have rp : 0<R := lt_min (by norm_num) (lt_min (lt_min hP hP') (lt_min (by positivity) (by positivity)))
  have rsmall := min_le_right (1/32768:ℝ) (min (min P P') (min (A/2) (B/2)))
  have rp₁ : R≤P := (rsmall.trans (min_le_left _ _)).trans (min_le_left _ _)
  have rp₂ : R≤P' := (rsmall.trans (min_le_left _ _)).trans (min_le_right _ _)
  have ra : 2*R≤A := by linarith only [(rsmall.trans (min_le_right _ _)).trans (min_le_left _ _)]
  have rb : 2*R≤B := by linarith only [(rsmall.trans (min_le_right _ _)).trans (min_le_right _ _)]
  have nk : K≤N := le_max_left _ _
  have nk' : K'≤N := le_max_right _ _
  have n1 := hK.trans nk
  refine ⟨N,R,n1,rp,min_le_left _ _,adjusted (-s),adjusted s,?_,?_⟩
  · intro ε q y he hq hy le hi
    have l := abs_le.mp (cA ε q y he hq hy le (hi.trans ra))
    have r := abs_le.mp (cB ε q y he hq hy le (hi.trans rb))
    have en0 := he.le.trans le
    have dt := mul_le_mul_of_nonneg_right d1 en0
    dsimp only [τ] at l r
    constructor
    · linarith only [l.1,dt,en0]
    constructor
    · linarith only [l.2,dt,en0]
    exact ⟨by linarith only [r.1,dt,en0],by linarith only [r.2,dt,en0]⟩
  · intro ε q y Q Y he hq hy hY u v lr hr
    let V := en ε q y
    have le : ε≤V := by linarith only [lr,mul_le_mul_of_nonneg_right n1 he.le]
    have hn : 0≤V := he.le.trans le
    have hi : V≤2*R := by linarith
    have errF := (abs_le.mp (e₁ ε q y Q Y he hq hy hY u v ((mul_le_mul_of_nonneg_right nk he.le).trans lr) (hr.trans rp₁))).1
    have errG := (abs_le.mp (e₂ ε q y Q Y he hq hy hY u v ((mul_le_mul_of_nonneg_right nk' he.le).trans lr) (hr.trans rp₂))).2
    have ycap : y^2≤V := by
      dsimp [V,en]
      linarith only [(normal_bounds hy).1,(pot_bounds he hq).1]
    have fupper := (abs_le.mp (cA ε q y he hq hy le (hi.trans ra))).2
    have glower := (abs_le.mp (cB ε q y he hq hy le (hi.trans rb))).1
    change adjusted (-s) ε q y-V≤d/16*V at fupper
    change -(d/16*V)≤adjusted s ε q y-V at glower
    change -((d/512)*(q^2+q*y^2+ε*V))≤ _-_-4/3*ε*V+(-(d/128))*(q^2+2*q*y^2-12*ε*y^2) at errF
    change _-_-4/3*ε*V+(d/128)*(q^2+2*q*y^2-12*ε*y^2) ≤ (d/512)*(q^2+q*y^2+ε*V) at errG
    let F := adjusted (-s) ε q y
    let G := adjusted s ε q y
    have cost₁ := mul_le_mul_of_nonneg_left ycap (mul_nonneg dp.le he.le)
    have cost₂ := mul_nonneg dp.le (sq_nonneg q)
    have cost₃ := mul_nonneg (mul_nonneg dp.le hq.le) (sq_nonneg y)
    have cost₄ := mul_nonneg (mul_nonneg dp.le he.le) hn
    have lf : (4/3-d/4)*ε*V ≤ adjusted (-s) ε Q Y-F := by
      dsimp only [F]; nlinarith only [errF,cost₁,cost₂,cost₃,cost₄]
    have ug : adjusted s ε Q Y-G≤(4/3+d/4)*ε*V := by
      dsimp only [G]; nlinarith only [errG,cost₁,cost₂,cost₃,cost₄]
    have cmpF := mul_le_mul_of_nonneg_left fupper (show 0≤(4/3-d)*ε by positivity [show 0≤(4:ℝ)/3-d by linarith])
    have cmpG := mul_le_mul_of_nonneg_left glower (show 0≤(4/3+d)*ε by positivity)
    have small := mul_le_mul_of_nonneg_right d1 (mul_nonneg (mul_nonneg dp.le he.le) hn)
    have cmpFlo := (abs_le.mp (cA ε q y he hq hy le (hi.trans ra))).1
    have dt := mul_le_mul_of_nonneg_right d1 hn
    have fn : 0≤F := by change -(d/16*V)≤F-V at cmpFlo; linarith only [cmpFlo,dt,hn]
    have gn : 0≤G := by change -(d/16*V)≤G-V at glower; linarith only [glower,dt,hn]
    have extendF := mul_le_mul_of_nonneg_right dh (mul_nonneg he.le fn)
    have extendG := mul_le_mul_of_nonneg_right dh (mul_nonneg he.le gn)
    change (1+(4/3-h)*ε)*F≤_ ∧ _≤(1+(4/3+h)*ε)*G
    change (4/3-d)*ε*(F-V)≤_ at cmpF
    change _≤(4/3+d)*ε*(G-V) at cmpG
    exact ⟨by nlinarith only [lf,cmpF,extendF,small,cost₄,mul_nonneg dp.le cost₄],
           by nlinarith only [ug,cmpG,extendG,small,cost₄]⟩

#print axioms band_of_estimates
end EoS.R4.Exit

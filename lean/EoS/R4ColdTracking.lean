module

public import EoS.R4ColdStatement
@[expose] public section
noncomputable section
namespace EoS.R4
open Set

theorem tracking_of_coldLocal : ColdTrackingImplication := by
  intro loc D T Y hT sol
  obtain ⟨L,ρ,S,hL,hρ,seed,step⟩ := loc D T Y hT sol
  let A := 2*L*(1+L^2)
  let B := 2*L^2
  let G := L*Real.exp (A*T+B*L)
  let C := (L+1)*G
  have lp : 0<L := by linarith
  have ap : 0 ≤ A := by dsimp [A]; positivity
  have bp : 0 ≤ B := by dsimp [B]; positivity
  have gp : 0<G := by dsimp [G]; positivity
  have cp : 0<C := by dsimp [C]; positivity
  let μ := min (1/L) ((ρ/(C+1))^2)
  have mp : 0<μ := lt_min (by positivity) (sq_pos_of_pos (by positivity))
  refine ⟨C,μ,cp,mp,?_⟩
  intro ε E x he hE hsmall hx k hk
  let o := orbit D ε x (Y 0)
  let t (i : ℕ) := (i:ℝ)*ε
  let Z (i : ℕ) := |(o i).z-Y (t i)|
  let R (i : ℕ) := coldRadius D S ε (o i)
  let W (i : ℕ) := R i+Z i
  let d := Real.sqrt (ε*(1+E))
  have dp : 0<d := by dsimp [d]; positivity
  have dsmall : d ≤ ρ/(C+1) := by
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, hsmall.trans (min_le_right _ _)⟩)
  have rawsmall := (le_div_iff₀ (show 0<C+1 by positivity)).mp dsmall
  have dρ : d ≤ ρ := by nlinarith only [rawsmall,mul_nonneg cp.le dp.le]
  have Cρ : C*d ≤ ρ := by nlinarith only [rawsmall,dp.le]
  have eps : ε ≤ 1/L := (show ε ≤ ε*(1+E) by nlinarith only [mul_nonneg he.le hE]).trans
      (hsmall.trans (min_le_left _ _))
  have e1 : ε ≤ 1 := eps.trans ((div_le_one lp).mpr hL)
  have t0 : t 0=0 := by simp [t]
  have ts (i : ℕ) : t (i+1)=t i+ε := by simp [t,add_mul]
  have Rpos (i : ℕ) : 0 ≤ R i := Real.sqrt_nonneg _
  have Zpos (i : ℕ) : 0 ≤ Z i := abs_nonneg _
  have Wpos (i : ℕ) : 0 ≤ W i := add_nonneg (Rpos i) (Zpos i)
  have init : W 0 ≤ L*d := by
    simpa [W,R,Z,o,t0,orbit,d] using seed ε E x he e1 hE hx
  have xn : x ≠ 0 := abs_pos.mp (hx ▸ mul_pos (Real.sqrt_pos.mpr he) (Real.exp_pos _))
  have xsmall : |x| ≤ d := by
    rw [hx]
    have a := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hE)
    calc
      _ ≤ Real.sqrt ε := by simpa using mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg _)
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith only [mul_nonneg he.le hE])
  let cap (i : ℕ) := L*d*Real.exp (A*(t i)-B*(o i).r)
  have all (i : ℕ) (hi : t i ≤ T) :
      (o i).x ≠ 0 ∧ |(o i).r|+|(o i).x|+Z i ≤ ρ ∧ W i ≤ cap i ∧
        |(o i).r|+Z i ≤ C*d := by
    induction i with
    | zero =>
      have zz : Z 0=0 := by simp [Z,o,t0,orbit]
      have r0 : (o 0).r=0 := rfl
      refine ⟨xn,?_,?_,?_⟩
      · simpa [o,orbit,zz] using xsmall.trans dρ
      · simpa [cap,t0,r0] using init
      · rw [r0,zz,abs_zero,add_zero]; positivity
    | succ i ih =>
      have prev : t i ≤ T := by rw [ts] at hi; linarith
      obtain ⟨nz,tube,wc,_⟩ := ih prev
      have hh := step ε (t i) he eps (show 0≤t i by dsimp [t]; positivity)
        ((ts i) ▸ hi) (o i) nz tube
      change (o (i+1)).x ≠ 0 ∧ |(o (i+1)).r| ≤ L ∧ |(o (i+1)).r|+|(o (i+1)).x| ≤ L*R (i+1) ∧
        (o (i+1)).r-(o i).r ≤ L*ε-(o i).x^2/L ∧
        R (i+1) ≤ (1+L*(ε+(o i).x^2))*R i ∧
        |(o (i+1)).z-Y (t i+ε)| ≤ (1+L*ε)*Z i+L*(ε+(o i).x^2)*R i at hh
      obtain ⟨nz',rB,rad,normal,grow,slide⟩ := hh
      rw [←ts i] at slide
      change Z (i+1) ≤ _ at slide
      let f := 2*L*(ε+(o i).x^2)
      have fp : 0 ≤ f := by dsimp [f]; positivity
      have wstep : W (i+1) ≤ (1+f)*W i := by
        dsimp only [W,f]
        nlinarith only [grow,slide,mul_nonneg (mul_nonneg lp.le he.le) (Zpos i),
          mul_nonneg (mul_nonneg lp.le (sq_nonneg (o i).x)) (Zpos i)]
      have weight : f ≤ A*ε+B*((o i).r-(o (i+1)).r) := by
        have nh := mul_le_mul_of_nonneg_right normal lp.le
        simp only [sub_mul,div_mul_cancel₀ _ lp.ne'] at nh
        dsimp [A,B,f]
        nlinarith only [mul_le_mul_of_nonneg_left nh lp.le]
      have wc' : W (i+1) ≤ cap (i+1) := by
        apply wstep.trans
        calc
          _ ≤ Real.exp f*W i := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp f]) (Wpos i)
          _ ≤ Real.exp f*cap i := mul_le_mul_of_nonneg_left wc (Real.exp_pos _).le
          _ ≤ _ := by
            dsimp only [cap]
            rw [ts,show Real.exp f*(L*d*Real.exp (A*t i-B*(o i).r))=
              L*d*(Real.exp (f+(A*t i-B*(o i).r))) by rw [Real.exp_add];ring]
            apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            linarith only [weight]
      have major : W (i+1) ≤ G*d := by
        apply wc'.trans
        dsimp only [G,cap]
        rw [mul_right_comm L d]
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) lp.le) dp.le
        have nr := (abs_le.mp rB).1
        nlinarith only [mul_le_mul_of_nonneg_left hi ap,mul_le_mul_of_nonneg_left nr bp]
      have both : |(o (i+1)).r|+|(o (i+1)).x|+Z (i+1) ≤ C*d := by
        dsimp only [C]
        dsimp only [W] at major
        nlinarith only [rad,major,mul_le_mul_of_nonneg_left major lp.le,Rpos (i+1),
          mul_nonneg lp.le (Zpos (i+1))]
      exact ⟨nz',both.trans Cρ,wc',by linarith only [both,abs_nonneg (o (i+1)).x]⟩
  exact (all k hk).2.2.2

example : type_of% tracking_of_coldLocal = ColdTrackingImplication := rfl
#print axioms tracking_of_coldLocal
end EoS.R4

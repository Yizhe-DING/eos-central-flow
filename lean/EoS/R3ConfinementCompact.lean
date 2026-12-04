module

public import EoS.R3ConfinementStatement
public import EoS.R3TrackingLocal
public import EoS.OscillationEnergy

@[expose] public section
noncomputable section
namespace EoS.R3.Action

private def base (u q : ℝ) := 10+u^2/2+q/4-Real.log q/2
private def shift (u q : ℝ) := u^3/6-u*(1-q/2)/2
private def cfPower (t u q : ℝ) := base u q+t*shift u q

private def score (t u q : ℝ) :=
  let m := u+t*u^2
  let f := 1-q/2
  let D := f+t*u*(2-q)
  let v := u+t*D
  let Q := q*(1+t*m)^2
  u^2*(2-q)+D^2/2+q*(2*u^2+m^2)/4-u^2/2+4*t*|u|^3+
    D*(v^2+v*u+u^2)/6-D*(1-Q/2)/2+u*q*(2*m+t*m^2)/4

private def tubeError (x : ℝ × (Fin 2 → ℝ)) :=
  let t := x.1
  let u := x.2 0
  let q := x.2 1
  let Q := q*(1+t*u+(t*u)^2)^2
  let v := u+t*(1-q/2)+t^2*u*(2-q)
  |score t u q-2*u^2| + |t*u| + |t*shift u q| + |t*shift v Q|

private theorem tubeZero (v : Fin 2 → ℝ) : tubeError (0,v)=0 := by
  simp only [tubeError,score,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,
    one_pow,mul_one,abs_zero,abs_eq_zero]
  ring

private theorem tube_step (R : ℝ) : ∃ ρ : ℝ, 0<ρ ∧ ∀ t u q : ℝ,
    0<t → t<ρ → |u| ≤ R → |q| ≤ R → 0<q →
    let Q := q*(1+t*u+(t*u)^2)^2
    let v := u+t*(1-q/2)+t^2*u*(2-q)
    0<Q ∧ |t*shift v Q| ≤ 1 ∧ |t*shift u q| ≤ 1 ∧
      cfPower t v Q ≤ cfPower t u q + t^2*(2*u^2+1) := by
  have hc : Continuous tubeError := by unfold tubeError score shift; fun_prop
  obtain ⟨ρ,hρ,hh⟩ := uniform_zero tubeError hc tubeZero R zero_lt_one
  refine ⟨ρ,hρ,?_⟩
  intro t u q ht htρ hu hq hp Q v
  have h := hh t ![u,q] (by rwa [abs_of_pos ht]) (fun i => by fin_cases i <;> assumption)
  change |score t u q-2*u^2|+|t*u|+|t*shift u q|+|t*shift v Q| < 1 at h
  have htU : |t*u| ≤ 1 := by linarith [abs_nonneg (score t u q-2*u^2), abs_nonneg (t*shift u q),abs_nonneg (t*shift v Q)]
  have hs : score t u q ≤ 2*u^2+1 := by linarith [le_abs_self (score t u q-2*u^2), abs_nonneg (t*u),abs_nonneg (t*shift u q),abs_nonneg (t*shift v Q)]
  have hu' : |t*shift u q| ≤ 1 := by linarith [abs_nonneg (score t u q-2*u^2), abs_nonneg (t*u),abs_nonneg (t*shift v Q)]
  have hv' : |t*shift v Q| ≤ 1 := by linarith [abs_nonneg (score t u q-2*u^2), abs_nonneg (t*u),abs_nonneg (t*shift u q)]
  have factor : 0<1+t*u+(t*u)^2 := by nlinarith only [sq_nonneg (t*u+1/2)]
  have dlog := (abs_le.mp (log_quadratic_remainder htU)).1
  rw [abs_mul,abs_of_pos ht] at dlog
  have ls : Real.log Q=Real.log q+2*Real.log (1+t*u+(t*u)^2) := by
    dsimp [Q]; rw [Real.log_mul hp.ne' (by positivity),Real.log_pow]; norm_num
  have alg : (v^2-u^2)/2+(Q-q)/4-
      (t*u+(t*u)^2/2-4*(t*|u|)^3)+t*(shift v Q-shift u q)=t^2*score t u q := by
    dsimp [v,Q,score,shift]; ring
  refine ⟨by dsimp [Q]; positivity,hv',hu',?_⟩
  unfold cfPower base
  rw [ls]
  linarith only [alg,dlog,mul_le_mul_of_nonneg_left hs (sq_nonneg t)]

private theorem cf_coercive (u q : ℝ) (hp : 0<q) :
    1+u^2+q ≤ 8*base u q ∧ -Real.log q ≤ 2*base u q := by
  have h := Real.log_le_sub_one_of_pos (show 0<q/4 by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at h
  have h4 := Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
  unfold base
  constructor <;> linarith [sq_nonneg u]

theorem conf_compact : ConfCompactStatement := by
  intro T M hT hM
  let A := 12+M
  have hA : 0 < A := by dsimp [A]; linarith
  let B := A*Real.exp (17*T)
  have exp1 : 1 ≤ Real.exp (17*T) := Real.one_le_exp (by linarith)
  have hAB : A ≤ B := by dsimp [B]; simpa using mul_le_mul_of_nonneg_left exp1 hA.le
  let R := 8*B+10
  have hR : 1 ≤ R := by dsimp [R]; linarith
  obtain ⟨ρ,hρ,step⟩ := tube_step R
  refine ⟨R,hR, ρ^2/4,by positivity,?_⟩
  intro ε E x he he' hE hEM hseed
  let t := Real.sqrt ε
  have ht : 0<t := Real.sqrt_pos.mpr he
  have ht2 : t^2=ε := Real.sq_sqrt he.le
  have htρ : t<ρ := (sq_lt_sq₀ ht.le hρ.le).mp (by nlinarith only [he',ht2,sq_pos_of_pos hρ])
  let q (k : ℕ) := 2*Confinement.scaledQ ε x k
  let u (k : ℕ) := Confinement.scaledY ε x k
  have qs (k : ℕ) : q k = (Confinement.orbit ε (x,0) k).1^2/ε := by
    dsimp [q,Confinement.scaledQ]; ring
  have initq : q 0=Real.exp (-2*E) := by
    rw [qs]; change x^2/ε=_
    rw [← sq_abs,hseed,mul_pow,Real.sq_sqrt he.le,← Real.exp_natCast_mul]
    field_simp; norm_num; ring_nf
  have initu : u 0=0 := by simp [u,Confinement.scaledY,Confinement.orbit]
  have next (k : ℕ) :
      q (k+1)=q k*(1+t*u k+(t*u k)^2)^2 ∧
      u (k+1)=u k+t*(1-q k/2)+t^2*u k*(2-q k) := by
    obtain ⟨dQ,du⟩ := Confinement.oscillation_recurrences he x k
    dsimp only [q,u,t]; rw [dQ,du]; constructor <;> ring
  have inv (k : ℕ) (hk : k*ε ≤ T) :
      0<q k ∧ |t*shift (u k) (q k)| ≤ 1 ∧
        cfPower t (u k) (q k)+1 ≤ A*Real.exp (17*(k:ℝ)*ε) := by
    induction k with
    | zero =>
      rw [initq,initu]
      have hq : Real.exp (-2*E) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      refine ⟨Real.exp_pos _,by simp [shift],?_⟩
      simp only [cfPower,base,shift,A,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 3 ≠ 0),zero_div,zero_mul,mul_zero,sub_zero,add_zero,
        Real.exp_zero,Real.log_exp,mul_one]
      linarith only [hq,hEM]
    | succ k ih =>
      have hk0 : k*ε ≤ T := by push_cast at hk; linarith
      obtain ⟨hp,hshift,hpwr⟩ := ih hk0
      have growth : A*Real.exp (17*(k:ℝ)*ε) ≤ B := by
        dsimp [B]; apply mul_le_mul_of_nonneg_left _ hA.le
        exact Real.exp_le_exp.mpr (by linarith only [hk0])
      have basele : base (u k) (q k) ≤ cfPower t (u k) (q k)+1 := by
        unfold cfPower; linarith [(abs_le.mp hshift).1]
      have co := (cf_coercive (u k) (q k) hp).1
      have gu : |u k| ≤ R := by dsimp [R]; exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u k+1/2)],by nlinarith [sq_nonneg (u k-1/2)]⟩
      have gq : |q k| ≤ R := by rw [abs_of_pos hp]; dsimp [R]; linarith [sq_nonneg (u k)]
      obtain ⟨hn,hs,_,inc⟩ := step t (u k) (q k) ht htρ gu gq hp
      obtain ⟨dq,du⟩ := next k
      rw [dq,du]
      refine ⟨hn,hs,?_⟩
      have rate : 2*(u k)^2+1 ≤ 17*(cfPower t (u k) (q k)+1) := by linarith [sq_nonneg (u k)]
      have pos : 0 ≤ cfPower t (u k) (q k)+1 := by linarith [sq_nonneg (u k)]
      rw [← du,← dq,ht2] at inc
      rw [← du,← dq]
      have bound := mul_le_mul_of_nonneg_left rate he.le
      calc
        _ ≤ (cfPower t (u k) (q k)+1)*(1+17*ε) := by linarith only [inc,bound]
        _ ≤ (A*Real.exp (17*(k:ℝ)*ε))*Real.exp (17*ε) :=
          mul_le_mul hpwr (by linarith [Real.add_one_le_exp (17*ε)]) (by positivity) (by positivity)
        _ = _ := by rw [mul_assoc,← Real.exp_add,Nat.cast_succ]; congr 2; ring
  intro k hk p
  obtain ⟨hp,hshift,hpwr⟩ := inv k hk
  have growth : A*Real.exp (17*(k:ℝ)*ε) ≤ B := by
    dsimp [B]; apply mul_le_mul_of_nonneg_left _ hA.le
    exact Real.exp_le_exp.mpr (by linarith only [hk])
  have basele : base (u k) (q k) ≤ B := by
    dsimp [cfPower] at hpwr; linarith [(abs_le.mp hshift).1]
  obtain ⟨co,lo⟩ := cf_coercive (u k) (q k) hp
  have xq : 0 < p.1^2/ε := qs k ▸ hp
  have hn : p.1 ≠ 0 := by intro h; rw [h] at xq; simp at xq
  have hlogs : Real.log (q k) = 2*Real.log (|p.1|/t) := by
    have hh : q k=(|p.1|/t)^2 := by rw [div_pow,sq_abs,ht2,qs]
    rw [hh,Real.log_pow]; norm_num
  change _ ∧ |Real.log (|p.1|/t)| ≤ R ∧ |u k| ≤ R
  refine ⟨hn,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · rw [hlogs] at lo; dsimp [R]; linarith
  · have := Real.log_le_sub_one_of_pos hp; rw [hlogs] at this; dsimp [R]; linarith [sq_nonneg (u k)]
  · dsimp [R]; nlinarith only [co,basele,hp,sq_nonneg (u k+1/2)]
  · dsimp [R]; nlinarith only [co,basele,hp,sq_nonneg (u k-1/2)]

#print axioms conf_compact
end EoS.R3.Action

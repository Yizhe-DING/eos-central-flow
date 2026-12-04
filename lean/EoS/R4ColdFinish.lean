module

public import EoS.R4ColdGeometry
public import EoS.R4ColdTracking
@[expose] public section
noncomputable section
namespace EoS.R4.Cold
open Set

theorem seed_radius {D : Data} {K ε z E x : ℝ} (hK : 1≤K) (he : 0<ε) (he1 : ε≤1)
    (hE : 0≤E) (hx : |x|=Real.sqrt ε*Real.exp (-E))
    (cb : |cubic D z|≤K) (bb : |beta D z|≤K) :
    coldRadius D (16*(K+1)^2) ε ⟨x,0,z⟩ ≤ 20*(K+1)^2*Real.sqrt (ε*(1+E)) := by
  let c := cubic D z
  let b := beta D z
  have kp : 0≤K := by linarith
  have sr := Real.sqrt_pos.mpr he
  have sx : |x|≤Real.sqrt ε := by
    rw [hx]; simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hE)) sr.le
  have sx1 : |x|≤1 := sx.trans ((Real.sqrt_le_one).mpr he1)
  have x₂ : x^2≤ε := by
    nlinarith only [sq_abs x,Real.sq_sqrt he.le,pow_le_pow_left₀ (abs_nonneg _) sx 2]
  have logx : Real.log (|x|/Real.sqrt ε) = -E := by simp [hx,sr.ne']
  have absG : |ε*b-x^2/2|≤ε*(K+1) := by
    have low := abs_sub (ε*b) (x^2/2)
    rw [abs_mul,abs_of_pos he,abs_of_nonneg (by positivity : 0≤x^2/2)] at low
    change |b|≤K at bb
    nlinarith only [low,mul_le_mul_of_nonneg_left bb he.le,x₂,he.le]
  have absC : |c*x|≤K := by
    rw [abs_mul]; simpa using mul_le_mul cb sx1 (abs_nonneg _) kp
  have prod := mul_le_mul absC absG (abs_nonneg _) kp
  rw [←abs_mul] at prod
  have neg := (abs_le.mp prod).1
  let G := 20*(K+1)^2
  have g1 : 1≤G := by dsimp [G]; nlinarith [sq_nonneg K]
  have gpos : 0≤G := by linarith
  have H : coldEnergy D (16*(K+1)^2) ε ⟨x,0,z⟩ ≤ G*(ε*(1+E)) := by
    change (0:ℝ)^2/2+x^2/4-ε*b*Real.log (|x|/Real.sqrt ε)-c*x*(ε*b-x^2/2)/2+
      16*(K+1)^2*ε ≤ _
    rw [logx]
    have bK := mul_le_mul_of_nonneg_left ((le_abs_self b).trans bb) (mul_nonneg he.le hE)
    dsimp [G]
    nlinarith only [neg,bK,x₂,mul_nonneg he.le (sq_nonneg K),mul_nonneg he.le kp,he.le,
      mul_nonneg (mul_nonneg he.le hE) (sq_nonneg K),mul_nonneg (mul_nonneg he.le hE) kp, mul_nonneg he.le hE]
  have pos : 0≤ε*(1+E) := by positivity
  apply (Real.sqrt_le_sqrt H).trans
  rw [Real.sqrt_mul gpos]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_iff).mpr ⟨gpos,by nlinarith only [mul_le_mul_of_nonneg_right g1 gpos]⟩

/-- Conversion of physical energy and tangent estimates to the nonnegative
scalar budget used in the discrete bootstrap. -/
theorem step_budget {D : Data} {S ε K : ℝ} {p q : Point} {z z' : ℝ}
    (k1 : 1≤K) (he : 0<ε) (e1 : ε≤1)
    (dom : ε+p.r^2+p.x^2+ε*|Real.log (|p.x|/Real.sqrt ε)| ≤ K*coldEnergy D S ε p)
    (dom' : q.r^2+q.x^2 ≤ K*coldEnergy D S ε q)
    (cost : coldEnergy D S ε q-coldEnergy D S ε p ≤
        K*(ε+p.x^2)*(ε+p.r^2+p.x^2+ε*|Real.log (|p.x|/Real.sqrt ε)|))
    (zt : |q.z-z'| ≤ (1+K*ε)*|p.z-z| + K*(ε+p.x^2)*Real.sqrt (ε+p.r^2+p.x^2)+K*ε^2) :
    |q.r|+|q.x| ≤ (4*K^2)*coldRadius D S ε q ∧
    coldRadius D S ε q ≤ (1+(4*K^2)*(ε+p.x^2))*coldRadius D S ε p ∧
    |q.z-z'| ≤ (1+(4*K^2)*ε)*|p.z-z|+(4*K^2)*(ε+p.x^2)*coldRadius D S ε p := by
  let H := coldEnergy D S ε p
  let H' := coldEnergy D S ε q
  let Q := ε+p.r^2+p.x^2
  let N := ε+p.x^2
  have kp : 0<K := by linarith
  have np : 0≤N := by dsimp [N]; positivity
  have qp : 0<Q := by dsimp [Q]; positivity
  have h : Q ≤ K*H := by
    change Q+_ ≤ K*H at dom; linarith only [dom,mul_nonneg he.le (abs_nonneg (Real.log (|p.x|/Real.sqrt ε)))]
  have hp := pos_of_mul_pos_right (qp.trans_le h) kp.le
  have hp' : 0≤H' := nonneg_of_mul_nonneg_right (show 0≤K*H' by
    exact (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans dom') kp
  have g : H'-H ≤ K^2*N*H := by
    change H'-H ≤ K*N*_ at cost
    exact cost.trans (by nlinarith only [mul_le_mul_of_nonneg_left dom (mul_nonneg kp.le np)])
  have hk : K≤4*K^2 := by nlinarith only [mul_le_mul_of_nonneg_left k1 kp.le,kp.le]
  have sr : Real.sqrt Q ≤ K*Real.sqrt H := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    nlinarith only [h,congrArg (fun x : ℝ => K^2*x) (Real.sq_sqrt hp.le),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k1 kp.le) hp.le]
  change |q.r|+|q.x| ≤ 4*K^2*Real.sqrt H' ∧ Real.sqrt H' ≤ (1+4*K^2*N)*Real.sqrt H ∧ _
  refine ⟨?_,?_,?_⟩
  · have bound : (|q.r|+|q.x|)^2 ≤ (4*K^2*Real.sqrt H')^2 := by
      have n1 := abs_nonneg q.x
      have kk : 2*K ≤ (4*K^2)^2 := by
        have ksq : K≤K^2 := by nlinarith only [mul_le_mul_of_nonneg_left k1 kp.le]
        have w : 1≤4*K^2 := by linarith
        nlinarith only [ksq,mul_le_mul_of_nonneg_right w (show 0≤4*K^2 by positivity),kp.le]
      nlinarith only [dom',sq_abs q.x,sq_abs q.r,sq_nonneg (|q.x|-|q.r|),
        mul_le_mul_of_nonneg_right kk hp',congrArg (fun x : ℝ => (4*K^2)^2*x) (Real.sq_sqrt hp')]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp bound
  · apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have hmain : H' ≤ (1+4*K^2*N)*H := by nlinarith only [g,mul_nonneg (mul_nonneg (sq_nonneg K) np) hp.le]
    have w : 1≤1+4*K^2*N := by linarith [mul_nonneg (sq_nonneg K) np]
    have hsq := mul_le_mul_of_nonneg_right w (show 0≤1+4*K^2*N by linarith)
    change H' ≤ ((1+4*K^2*N)*Real.sqrt H)^2
    nlinarith only [congrArg (fun v : ℝ => (1+4*K^2*N)^2*v) (Real.sq_sqrt hp.le),
      hmain,mul_le_mul_of_nonneg_right hsq hp.le]
  · have ne : ε≤N := by dsimp [N]; linarith [sq_nonneg p.x]
    have eq : ε≤Real.sqrt Q := (Real.le_sqrt he.le qp.le).mpr (by dsimp [Q]; nlinarith only [mul_le_mul_of_nonneg_left e1 he.le,sq_nonneg p.r,sq_nonneg p.x])
    have esq : ε^2 ≤ N*(K*Real.sqrt H) := by nlinarith only [mul_le_mul ne (eq.trans sr) he.le np]
    have rel := mul_le_mul_of_nonneg_left sr (mul_nonneg kp.le np)
    have pos := mul_nonneg np (Real.sqrt_nonneg H)
    change _ ≤ (1+4*K^2*ε)*_+4*K^2*N*Real.sqrt H
    change _ ≤ (1+K*ε)*_+K*N*Real.sqrt Q+K*ε^2 at zt
    nlinarith only [zt,rel,mul_le_mul_of_nonneg_left esq kp.le,
      mul_le_mul_of_nonneg_right hk (mul_nonneg he.le (abs_nonneg (p.z-z))),
      mul_nonneg (sq_nonneg K) pos]

end EoS.R4.Cold

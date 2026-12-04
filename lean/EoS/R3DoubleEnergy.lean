module

public import EoS.R3DoubleTrackingStatement
public import EoS.R3TrackingLocal

@[expose] public section
noncomputable section
namespace EoS.R3.DoubleTracking

/-- Coordinates (a₁,a₂,U₁₁,U₁₂,U₂₂) after division by δ. -/
abbrev Phase := Fin 5 → ℝ
def q (p : Phase) := (p 0)^2+(p 1)^2
def frobSq (p : Phase) := (p 2)^2+2*(p 3)^2+(p 4)^2
def Q (p : Phase) := (q p+frobSq p)/2
def tr (p : Phase) := p 2+p 4
def detU (p : Phase) := p 2*p 4-(p 3)^2
def Ua (p : Phase) := p 2*p 0+p 3*p 1
def Ub (p : Phase) := p 3*p 0+p 4*p 1
def ang (p : Phase) := p 0*Ub p-p 1*Ua p
def H (p : Phase) := 200+Q p-2*Real.log |ang p|

def d₁ (p : Phase) : Phase :=
  ![Ua p,Ub p,2-(p 0)^2,-(p 0*p 1),2-(p 1)^2]
def d₂ (p : Phase) : Phase :=
  ![(p 2*Ua p+p 3*Ub p)/4,(p 3*Ua p+p 4*Ub p)/4,
    -Ua p*p 0/2,-(Ua p*p 1+Ub p*p 0)/4,-Ub p*p 1/2]

def raw (δ : ℝ) (p : Phase) (i : Fin 5) := p i+δ*d₁ p i+δ^2*d₂ p i
def next (δ : ℝ) (p : Phase) : Phase :=
  ![-raw δ p 0,-raw δ p 1,raw δ p 2,raw δ p 3,raw δ p 4]

private def quad (δ x f g : ℝ) := x*g+(f+δ*g)^2/2
private def eRem (δ : ℝ) (p : Phase) :=
  let v (i : Fin 5) := quad δ (p i) (d₁ p i) (d₂ p i)
  v 0+v 1+v 2+2*v 3+v 4

private def wRem (δ : ℝ) (p : Phase) :=
  let f := 1-δ^2*detU p/4
  let g := 1+δ*tr p/4
  detU p/2 + (tr p/2+δ*detU p/4)^2 +
    (g-f/4)*(p 0*raw δ p 0+p 1*raw δ p 1) +
    δ*g/4*(Ua p*raw δ p 0+Ub p*raw δ p 1)

private def score (δ : ℝ) (p : Phase) :=
  eRem δ p-2*wRem δ p+4*(tr p+δ*wRem δ p)^2

private def tubeError (x : ℝ × Phase) :=
  let δ := x.1
  let p := x.2
  |score δ p-score 0 p| + |δ*(tr p+δ*wRem δ p)| + |δ*tr p| + |δ*tr (next δ p)| +
    |δ| *(|p 2|+2*|p 3|+|p 4|)

set_option maxHeartbeats 3200000 in
private theorem w_update (t : ℝ) (p : Phase) :
    ang (next t p)=ang p*(1+t*tr p+t^2*wRem t p) := by
  dsimp [ang,next,raw,d₁,d₂,wRem,detU,tr,Ua,Ub]; ring

private theorem energy_update (t : ℝ) (p : Phase) :
    Q (next t p)-Q p=2*t*tr p+t^2*eRem t p := by
  dsimp [Q,q,frobSq,next,raw,d₁,d₂,Ua,Ub,eRem,quad,tr]; ring

theorem trace_update (t : ℝ) (p : Phase) :
    tr (next t p)=tr p+t*(4-q p)-t^2*(p 0*Ua p+p 1*Ub p)/2 := by
  dsimp [tr,next,raw,d₁,d₂,q]; ring

private theorem zero_energy (p : Phase) :
    eRem 0 p=((Ua p)^2+(Ub p)^2)/4+4-2*q p+(q p)^2/2 := by
  dsimp [eRem,quad,d₁,d₂,q,Ua,Ub]; ring

private theorem zero_ratio (p : Phase) :
    wRem 0 p=detU p/2+(tr p)^2/4+3*q p/4 := by
  dsimp [wRem,raw,q]; ring

theorem basic (p : Phase) :
    0 ≤ q p ∧ 0 ≤ frobSq p ∧ 0 ≤ Q p ∧ ∀ i, (p i)^2 ≤ 2*Q p := by
  have v (i : Fin 5) := sq_nonneg (p i)
  dsimp [q,frobSq,Q,q,frobSq]
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  intro i
  fin_cases i <;> norm_num <;> linarith [v 0,v 1,v 2,v 3,v 4]

private theorem zero_growth (p : Phase) : score 0 p+1 ≤ 25*(1+q p)*(1+Q p) := by
  have cs : (Ua p)^2+(Ub p)^2 ≤ frobSq p*q p := by
    dsimp [Ua,Ub,frobSq,q]
    nlinarith only [sq_nonneg (p 2*p 1-p 3*p 0),sq_nonneg (p 3*p 1-p 4*p 0)]
  have ds : -detU p ≤ frobSq p/2 := by dsimp [detU,frobSq]; nlinarith only [sq_nonneg (p 2+p 4)]
  have ts : (tr p)^2 ≤ 2*frobSq p := by dsimp [tr,frobSq]; nlinarith only [sq_nonneg (p 2-p 4),sq_nonneg (p 3)]
  simp only [score,zero_energy,zero_ratio,zero_mul,add_zero]
  dsimp only [Q]
  nlinarith only [cs,ds,ts,(basic p).1,(basic p).2.1,mul_nonneg (basic p).1 (basic p).2.1,
    sq_nonneg (q p),sq_nonneg (tr p)]

theorem coercive (p : Phase) (hn : ang p ≠ 0) : 1+Q p ≤ 2*H p := by
  let L := 1+2*Q p
  have hL : 0 < L := by dsimp [L]; linarith [(basic p).2.2.1]
  have hc (i : Fin 5) : |p i| ≤ L := by
    dsimp [L]; exact abs_le.mpr ⟨by nlinarith only [(basic p).2.2.2 i,sq_nonneg (p i+1/2)],
      by nlinarith only [(basic p).2.2.2 i,sq_nonneg (p i-1/2)]⟩
  have pair (i j k l : Fin 5) : |p i*p j+p k*p l| ≤ 2*(L*L) := calc
    _ ≤ |p i*p j|+|p k*p l| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul]
      linarith only [mul_le_mul (hc i) (hc j) (abs_nonneg _) hL.le,
        mul_le_mul (hc k) (hc l) (abs_nonneg _) hL.le]
  have hw : |ang p| ≤ 4*L^3 := calc
    _ ≤ |p 0*Ub p|+|p 1*Ua p| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul]
      have hu : |Ub p| ≤ 2*(L*L) := pair 3 0 4 1
      have hv : |Ua p| ≤ 2*(L*L) := pair 2 0 3 1
      linarith only [mul_le_mul (hc 0) hu (abs_nonneg (Ub p)) hL.le,
        mul_le_mul (hc 1) hv (abs_nonneg (Ua p)) hL.le]
  have hlog := Real.log_le_log (abs_pos.mpr hn) hw
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hlog
  have hl := Real.log_le_sub_one_of_pos (show 0<L/24 by positivity)
  rw [Real.log_div hL.ne' (by norm_num)] at hl
  have h24 := Real.log_le_sub_one_of_pos (show (0:ℝ)<24 by norm_num)
  have h4 := Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
  unfold H
  dsimp [L] at hl hlog
  linarith only [hl,hlog,h24,h4]

private theorem log_small {x : ℝ} (hx : |x| ≤ 1/4) : x-2*x^2 ≤ Real.log (1+x) := by
  have hp : 0 < 1+x := by linarith [(abs_le.mp hx).1]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have hh := mul_le_mul_of_nonneg_right h hp.le
  have bound : (x-Real.log (1+x))*(1+x) ≤ x^2 := by nlinarith only [hh,inv_mul_cancel₀ hp.ne']
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith only [bound,mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith [(abs_le.mp hx).1])]

private theorem tube_cont : Continuous tubeError := by
  unfold tubeError score eRem wRem quad tr next detU
  simp [raw,d₁,d₂,Ua,Ub]
  fun_prop

theorem local_step (R : ℝ) : ∃ ρ : ℝ, 0<ρ ∧ ∀ t p, 0<t → t<ρ → (∀ i, |p i| ≤ R) →
    ang p ≠ 0 → ang (next t p) ≠ 0 ∧ |t*tr p| ≤ 1 ∧ |t*tr (next t p)| ≤ 1 ∧
    t^2*(1+q p) ≤ 9*t^2+2*t*(tr p-tr (next t p)) ∧
    H (next t p) ≤ H p*(1+50*t^2*(1+q p)) := by
  obtain ⟨ρ,hρ,bnd⟩ := uniform_zero tubeError tube_cont (by intro p; simp [tubeError]) R
    (by norm_num : (0:ℝ)<1/4)
  refine ⟨ρ,hρ,?_⟩
  intro t p ht htρ hp hn
  have h := bnd t p (by rwa [abs_of_pos ht]) hp
  let w := t*(tr p+t*wRem t p)
  let m := |p 2|+2*|p 3|+|p 4|
  have hm : 0 ≤ m := by dsimp [m]; positivity
  change |score t p-score 0 p|+|w|+|t*tr p|+|t*tr (next t p)|+|t| *m < 1/4 at h
  rw [abs_of_pos ht] at h
  have abs1 := abs_nonneg (score t p-score 0 p)
  have abs2 := abs_nonneg w
  have abs3 := abs_nonneg (t*tr p)
  have abs4 := abs_nonneg (t*tr (next t p))
  have pos5 := mul_nonneg ht.le hm
  have hw : |w| ≤ 1/4 := by linarith only [h,abs1,abs3,abs4,pos5]
  have hw' : 0<1+w := by linarith only [(abs_le.mp hw).1]
  have eqw : ang (next t p) = ang p*(1+w) := by rw [w_update]; dsimp [w]; ring
  refine ⟨eqw ▸ mul_ne_zero hn hw'.ne',by linarith only [h,abs1,abs2,abs4,pos5],
    by linarith only [h,abs1,abs2,abs3,pos5],?_,?_⟩
  · have dotbd : -(p 0*Ua p+p 1*Ub p) ≤ q p*m := by
      have prod (i : Fin 5) (k : ℝ) (hk : |k| ≤ q p) : -(p i*k) ≤ |p i| *q p := calc
        _ ≤ |p i*k| := neg_le_abs _
        _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)
      have ab : |p 0*p 1| ≤ q p := by
        dsimp [q]; exact abs_le.mpr ⟨by nlinarith [sq_nonneg (p 0+p 1),sq_nonneg (p 0),sq_nonneg (p 1)],
          by nlinarith [sq_nonneg (p 0-p 1),sq_nonneg (p 0),sq_nonneg (p 1)]⟩
      have aa : |(p 0)^2| ≤ q p := by rw [abs_of_nonneg (sq_nonneg _)]; dsimp [q]; linarith [sq_nonneg (p 1)]
      have bb : |(p 1)^2| ≤ q p := by rw [abs_of_nonneg (sq_nonneg _)]; dsimp [q]; linarith [sq_nonneg (p 0)]
      dsimp only [Ua,Ub,m]; linarith only [prod 2 _ aa,prod 3 _ ab,prod 4 _ bb]
    have hm' : t*m ≤ 1 := by linarith only [h,abs1,abs2,abs3,abs4]
    have hpaid : -(t*(p 0*Ua p+p 1*Ub p)) ≤ q p := by
      linarith only [mul_le_mul_of_nonneg_left dotbd ht.le,mul_le_mul_of_nonneg_left hm' (basic p).1]
    rw [trace_update]
    nlinarith only [mul_le_mul_of_nonneg_left hpaid (sq_nonneg t)]
  · have he := energy_update t p
    have sc : score t p ≤ 25*(1+q p)*(1+Q p) := by
      linarith only [zero_growth p,h,le_abs_self (score t p-score 0 p),abs2,abs3,abs4,pos5]
    have hlog := log_small hw
    have ch : H (next t p)-H p ≤ t^2*score t p := by
      unfold H
      rw [eqw,abs_mul,abs_of_pos hw',Real.log_mul (abs_pos.mpr hn).ne' hw'.ne']
      dsimp only [w] at hlog
      dsimp only [score]
      linarith only [he,hlog]
    have co := mul_le_mul_of_nonneg_left (coercive p hn)
      (show 0 ≤ 25*(1+q p)*t^2 by have := (basic p).1; positivity)
    linarith only [ch,mul_le_mul_of_nonneg_left sc (sq_nonneg t),co]

end EoS.R3.DoubleTracking

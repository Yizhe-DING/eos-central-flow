module

public import EoS.R3DoubleEnergy
public import EoS.R3DoubleEntry

@[expose] public section
noncomputable section
namespace EoS.R3.DoubleTracking
open EoS.TwoModeData

private def fast (t : ℝ) (s : Phase) : ℕ → Phase
  | 0 => s
  | k+1 => next t (fast t s k)

private theorem fast_bound (s : Phase) (hn : ang s ≠ 0) (T : ℝ) (hT : 0 ≤ T) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ η : ℝ, 0<η ∧ ∀ t : ℝ, 0<t → t≤η →
    ∀ k : ℕ, (k:ℝ)*t^2 ≤ T → ∀ i, |fast t s k i| ≤ R := by
  let A := H s
  have ha : 0<A := by dsimp [A]; linarith [coercive s hn,(basic s).2.2.1]
  let B := A*Real.exp (50*(9*T+4))
  have hB : A≤B := by
    simpa [B] using mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith : 0≤50*(9*T+4))) ha.le
  let R := 4*B+2
  have RF (p : Phase) (hnp : ang p ≠ 0) (bound : H p ≤ B) (i : Fin 5) : |p i| ≤ R := by
    dsimp [R]; exact abs_le.mpr ⟨by nlinarith only [coercive p hnp,(basic p).2.2.2 i,bound,sq_nonneg (p i+1/2)],
      by nlinarith only [coercive p hnp,(basic p).2.2.2 i,bound,sq_nonneg (p i-1/2)]⟩
  obtain ⟨ρ,hρ,localB⟩ := local_step R
  refine ⟨R,by dsimp [R]; linarith,ρ/2,by positivity,?_⟩
  intro t ht htρ
  have hs : ∀ i, |s i| ≤ R := RF s hn hB
  have ih0 := (localB t s ht (by linarith) hs hn).2.1
  let S (k : ℕ) := 50*(9*(k:ℝ)*t^2+2*t*(tr s-tr (fast t s k)))
  have inv (k : ℕ) (hk : k*t^2 ≤ T) :
      ang (fast t s k) ≠ 0 ∧ (∀ i, |fast t s k i| ≤ R) ∧ H (fast t s k) ≤ A*Real.exp (S k) := by
    induction k with
    | zero => simpa [fast,A,S] using And.intro hn hs
    | succ k ih =>
      have hk0 : k*t^2 ≤ T := by push_cast at hk; linarith only [hk,sq_nonneg t]
      obtain ⟨hnp,hp,hF⟩ := ih hk0
      let p := fast t s k
      let n := next t p
      obtain ⟨hn',_,htr,paid,inc⟩ := localB t p ht (by linarith) hp hnp
      have growth : S k+50*t^2*(1+q p) ≤ S (k+1) := by
        dsimp only [S]; rw [Nat.cast_add,Nat.cast_one]; change _ ≤ 50*(9*((k:ℝ)+1)*t^2+2*t*(tr s-tr n))
        change t^2*(1+q p) ≤ 9*t^2+2*t*(tr p-tr n) at paid
        change 50*(9*(k:ℝ)*t^2+2*t*(tr s-tr p))+_ ≤ _
        linarith only [paid]
      have hF' : H n ≤ A*Real.exp (S (k+1)) := calc
        _ ≤ H p*(1+50*t^2*(1+q p)) := inc
        _ ≤ (A*Real.exp (S k))*Real.exp (50*t^2*(1+q p)) :=
          mul_le_mul hF (by linarith [Real.add_one_le_exp (50*t^2*(1+q p))])
            (by have := (basic p).1; positivity) (by positivity)
        _ ≤ _ := by
          rw [mul_assoc,← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr growth) ha.le
      have ST : S (k+1) ≤ 50*(9*T+4) := by
        change 50*(9*((k+1:ℕ):ℝ)*t^2+2*t*(tr s-tr n)) ≤ _
        change |t*tr n| ≤ 1 at htr
        linarith only [hk,(abs_le.mp htr).1,(abs_le.mp ih0).2]
      exact ⟨hn',RF n hn' (hF'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ST) ha.le)),hF'⟩
  exact fun k hk => (inv k hk).2.1

private def encode (t : ℝ) (p : Phase) := initial t (p 0,p 1) (p 2,p 3,p 4)

private theorem injective_psi : Function.Injective psi := by
  rintro ⟨a,b,c⟩ ⟨u,v,w⟩ eq
  have d1 := congrArg Prod.fst eq
  have d2 := congrArg (fun m : Sym => m.2.2) eq
  have d3 := congrArg (fun m : Sym => m.2.1) eq
  dsimp [psi] at *
  exact Prod.ext (by linarith) (Prod.ext (by linarith) d3)

private theorem compatible (t : ℝ) (p : Phase) :
    DoubleEntry.step (t^2) (encode t p) = encode t (next t p) := by
  obtain ⟨dx,dy⟩ := DoubleEntry.update (t^2) (encode t p)
  apply Prod.ext
  · rw [dx]; ext <;> dsimp [encode,initial,next,raw,d₁,d₂,Ua,Ub,DoubleEntry.halfApply,DoubleEntry.applySym,psi] <;> ring
  · apply injective_psi; rw [dy]
    ext <;> dsimp [encode,initial,next,raw,d₁,d₂,Ua,Ub,DoubleEntry.halfApply,DoubleEntry.applySym,psi] <;> ring

private theorem window {t R : ℝ} (ht : 0 < t) (z m err : ℕ → ℝ)
    (c : ℝ) (rec : ∀ j, z (j+1)=z j+t*(c-m j)+t^2*err j)
    (k N : ℕ) (hN : 0<N) (h0 : |z k| ≤ R) (h1 : |z (k+N)| ≤ R)
    (he : ∀ j ∈ Finset.range N, |err (k+j)| ≤ 2*R^3) :
    |(∑ j ∈ Finset.range N, m (k+j))/(N:ℝ)-c| ≤
      2*R^3*t+2*R/((N:ℝ)*t) := by
  have tel (n : ℕ) :
      t*(∑ j ∈ Finset.range n, m (k+j)) = (n:ℝ)*t*c+z k-z (k+n)+t^2*(∑ j ∈ Finset.range n, err (k+j)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_succ,Nat.add_succ,rec,mul_add,ih]; ring
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  let S := ∑ j ∈ Finset.range N, err (k+j)
  have Sb : |S| ≤ (N:ℝ)*(2*R^3) := calc
    _ ≤ ∑ j ∈ Finset.range N, |err (k+j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range N, 2*R^3 := Finset.sum_le_sum he
    _ = _ := by simp
  have eq : (∑ j ∈ Finset.range N, m (k+j))/(N:ℝ)-c =
      ((z k-z (k+N))+t^2*S)/((N:ℝ)*t) := by
    field_simp; dsimp only [S]; linear_combination tel N
  rw [eq,abs_div,abs_of_pos (mul_pos hNp ht),div_le_iff₀ (mul_pos hNp ht)]
  have he' := abs_add_le (z k-z (k+N)) (t^2*S)
  rw [abs_mul,abs_of_nonneg (sq_nonneg t)] at he'
  have div : 2*R/((N:ℝ)*t)*((N:ℝ)*t)=2*R := div_mul_cancel₀ _ (mul_pos hNp ht).ne'
  rw [add_mul,div]
  linarith only [abs_sub (z k) (z (k+N)),h0,h1,he',mul_le_mul_of_nonneg_left Sb (sq_nonneg t)]

private def seed (a : Normal) (U : Sym) : Phase := ![a.1,a.2,U.1,U.2.1,U.2.2]

private theorem rep (t : ℝ) (a : Normal) (U : Sym) (n : ℕ) :
    orbit t a U n = encode t (fast t (seed a U) n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit,ih,compatible]; rfl

private theorem physical_size (t R : ℝ) (ht : 0<t) (p : Phase)
    (h : ∀ i, |p i|≤R) : size₁ (encode t p) ≤ 5*R*t := by
  have hs : |p 2+p 4|≤2*R := by linarith only [abs_add_le (p 2) (p 4),h 2,h 4]
  have hd : |p 2-p 4|≤2*R := by linarith only [abs_sub (p 2) (p 4),h 2,h 4]
  simp only [size₁,encode,initial,abs_mul,abs_div,abs_of_pos ht,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_left hs ht.le,mul_le_mul_of_nonneg_left hd ht.le,
    mul_le_mul_of_nonneg_left (h 0) ht.le,mul_le_mul_of_nonneg_left (h 1) ht.le,mul_le_mul_of_nonneg_left (h 3) ht.le]

private def idx (i j : Fin 2) : Fin 5 := if i=0 then (if j=0 then 2 else 3) else (if j=0 then 3 else 4)
private def amp (p : Phase) (i : Fin 2) := if i=0 then p 0 else p 1

private theorem coordinate_step (t : ℝ) (p : Phase) (i j : Fin 2) :
    next t p (idx i j) = p (idx i j)+t*((if i=j then 2 else 0)-amp p i*amp p j)+t^2*d₂ p (idx i j) := by
  fin_cases i <;> fin_cases j <;> dsimp [idx,amp,next,raw,d₁] <;> ring

private theorem cubic_error (p : Phase) (R : ℝ) (hR : 0≤R) (h : ∀ i, |p i|≤R) (i j : Fin 2) :
    |d₂ p (idx i j)| ≤ 2*R^3 := by
  have pair (m n : Fin 5) : |p m*p n|≤R^2 := by
    rw [abs_mul,pow_two]; exact mul_le_mul (h m) (h n) (abs_nonneg _) hR
  have ha : |Ua p|≤2*R^2 := by
    dsimp [Ua]; linarith only [abs_add_le (p 2*p 0) (p 3*p 1),pair 2 0,pair 3 1]
  have hb : |Ub p|≤2*R^2 := by
    dsimp [Ub]; linarith only [abs_add_le (p 3*p 0) (p 4*p 1),pair 3 0,pair 4 1]
  have trip (P : ℝ) (hh : |P|≤2*R^2) (m : Fin 5) : |P*p m|≤2*R^3 := by
    rw [abs_mul]; calc
      _ ≤ (2*R^2)*R := mul_le_mul hh (h m) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have cross := abs_add_le (Ua p*p 1) (Ub p*p 0)
  have crossNeg := abs_add_le (-(Ub p*p 0)) (-(Ua p*p 1))
  simp only [abs_neg] at crossNeg
  have f := trip _ ha 0
  have g := trip _ hb 1
  have b := trip _ ha 1
  have c := trip _ hb 0
  simp only [abs_mul] at f g
  fin_cases i <;> fin_cases j <;> norm_num [idx,d₂,abs_div,abs_mul,abs_neg] <;>
    first | linarith only [f,g,cross,crossNeg,b,c,show 0≤R^3 by positivity]

theorem tracking : TrackingStatement := by
  intro a U hc T hT
  let s := seed a U
  have hn : ang s ≠ 0 := hc
  obtain ⟨R,hR,η,hη,bound⟩ := fast_bound s hn T hT
  let K := 10*(R+R^3+1)
  have hRp : 0<R := by linarith
  have hK : 0<K := by dsimp [K]; positivity
  have h5 : 5*R≤K := by dsimp [K]; linarith [show 0≤R^3 by positivity]
  have h3 : 2*R^3≤K := by dsimp [K]; linarith [show 0≤R^3 by positivity]
  have h2 : 2*R≤K := by dsimp [K]; linarith [show 0≤R^3 by positivity]
  refine ⟨K,hK,η,hη,?_⟩
  intro t ht htη
  let p := fast t s
  have bound' (k : ℕ) (hk : (k:ℝ)*t^2≤T) : ∀ i, |p k i|≤R := bound t ht htη k hk
  constructor
  · intro k hk; rw [rep]
    exact (physical_size t R ht (p k) (bound' k hk)).trans (mul_le_mul_of_nonneg_right h5 ht.le)
  intro k N hN hTN i j
  have short (m : ℕ) (hm : m≤N) : ((k+m:ℕ):ℝ)*t^2≤T := by
    push_cast
    exact (mul_le_mul_of_nonneg_right (add_le_add_right (by exact_mod_cast hm) _) (sq_nonneg t)).trans hTN
  have start : (k:ℝ)*t^2≤T := by simpa using short 0 (Nat.zero_le _)
  have endp := short N le_rfl
  have rate := window ht (fun n => p n (idx i j)) (fun n => amp (p n) i*amp (p n) j)
    (fun n => d₂ (p n) (idx i j)) (if i=j then 2 else 0) (fun n => coordinate_step t (p n) i j)
    k N hN (bound' k start _) (bound' (k+N) endp _) (fun m hm =>
      cubic_error (p (k+m)) R hRp.le (bound' _ (short m (Nat.le_of_lt (Finset.mem_range.mp hm)))) i j)
  have ch (n : ℕ) (i : Fin 2) : component (orbit t a U n).1 i=t*amp (p n) i := by
    rw [rep]; fin_cases i <;> rfl
  have eq : (∑ m ∈ Finset.range N, component (orbit t a U (k+m)).1 i*component (orbit t a U (k+m)).1 j) =
      t^2*(∑ m ∈ Finset.range N, amp (p (k+m)) i*amp (p (k+m)) j) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl
    intro m _; rw [ch,ch]; ring
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  rw [eq,show ∀ x:ℝ,t^2*x/((N:ℝ)*t^2)=x/N from fun x => by field_simp]
  apply rate.trans
  rw [mul_add,div_eq_mul_inv,one_div]
  exact add_le_add (mul_le_mul_of_nonneg_right h3 ht.le)
    (mul_le_mul_of_nonneg_right h2 (by positivity))

theorem witness : WitnessStatement := by
  constructor
  · norm_num [cyclic]
  intro t _
  constructor <;> ext <;> simp [initial,psi,scale] <;> ring

#print axioms tracking
#print axioms witness
end EoS.R3.DoubleTracking

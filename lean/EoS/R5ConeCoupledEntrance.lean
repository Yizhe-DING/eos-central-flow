module
public import EoS.R5ConeCoupledIteration

/- Goal: admit every bounded stable entrance in the actual normalized orbit.
   Progress: one unprepared step then the exact prepared full-horizon law.
   Next: return to physical observables and the footpoint covariance. -/
@[expose] public section
noncomputable section
namespace EoS.R5.CoupledPolynomial
open R3.Action R4.Action Set
open scoped ContDiff

/-- The non-slaved input only enters the first physical step. Both its change
    of area and its exit stable residual are uniform on the initial compact. -/
theorem first_step (a C d : ℝ) (S : Set Point) (hs : IsCompact S)
    (nz : ∀ p ∈ S, p.1.1 ≠ 0) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t p, 0 ≤ t → t ≤ 1/L → p ∈ S →
      let q := enter a C d t p
      q.1.1 ≠ 0 ∧ |oscArea p.1| ≤ L ∧ |q.2| ≤ L ∧ |oscArea q.1-oscArea p.1| ≤ L*t := by
  let q (z : ℝ × Point) := enter a C d z.1 z.2
  let base (z : ℝ × Point) := z.2.1
  have sq : ContDiff ℝ ∞ q := by unfold q enter; fun_prop
  have sb : ContDiff ℝ ∞ base := contDiff_snd.fst
  let U := {z : ℝ × Point | (base z).1 ≠ 0 ∧ (q z).1.1 ≠ 0}
  have op : IsOpen U := (isOpen_ne_fun sb.continuous.fst continuous_const).inter
    (isOpen_ne_fun sq.continuous.fst.fst continuous_const)
  have inside (p : Point) (hp : p ∈ S) : (0,p) ∈ U := by
    have hn := nz p hp
    exact ⟨hn,by simpa [q,enter] using hn⟩
  have sm {g : ℝ × Point → Phase} (sg : ContDiff ℝ ∞ g) (ng : ∀ z ∈ U, (g z).1 ≠ 0) :
      ContDiffOn ℝ ∞ (fun z => oscArea (g z)) U := by
    let fr (z : ℝ × Point) : CircleState := (1,Real.log (g z).1,(g z).2)
    have sf : ContDiffOn ℝ ∞ fr U := contDiffOn_const.prodMk
      ((sg.fst.contDiffOn.log ng).prodMk sg.snd.contDiffOn)
    exact physical_differentials.1.comp sf (fun z _ => frame_in (g z))
  have F0 := sm sb (fun _ hz => hz.1)
  have F1 := sm sq.fst (fun _ hz => hz.2)
  obtain ⟨A,hA,h0⟩ := compact_flat op hs inside F0 0 (by omega)
  obtain ⟨B,hB,h1⟩ := compact_flat op hs inside sq.snd.contDiffOn 0 (by omega)
  obtain ⟨D,hD,jump⟩ := compact_flat op hs inside (F1.sub F0) 1 (by
    intro p hp j hj
    have : j = 0 := by omega
    subst j
    simp [q,enter,timeJet,base,oscArea,frame,Real.log_neg_eq_log])
  let L := A+B+D
  have hL : 1 ≤ L := by dsimp [L]; linarith
  refine ⟨L,hL,?_⟩
  intro t p ht htL hp
  have small (r : ℝ) (hr : 1 ≤ r) (rel : r ≤ L) := htL.trans (one_div_le_one_div_of_le (by linarith : 0 < r) rel)
  have f := (h0 t p ht (small _ hA (by dsimp [L]; linarith)) hp).2
  have e := (h1 t p ht (small _ hB (by dsimp [L]; linarith)) hp).2
  have j := jump t p ht (small _ hD (by dsimp [L]; linarith)) hp
  refine ⟨j.1.2,?_,?_,?_⟩
  · simp only [pow_zero,mul_one] at f; exact f.trans (by dsimp [L]; linarith)
  · simp only [pow_zero,mul_one] at e; exact e.trans (by dsimp [L]; linarith)
  · simpa only [pow_one] using j.2.trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith : D ≤ L) (pow_nonneg ht 1))

/-- Full-horizon O(√ε) drift for all compact unprepared normalized initial
    inputs, including the first iterate. -/
theorem raw_propagation (φ ψ a T : ℝ) (hT : 0 ≤ T) (S : Set Point) (hs : IsCompact S)
    (nz : ∀ p ∈ S, p.1.1 ≠ 0) : ∃ H μ : ℝ, 0 < H ∧ 0 < μ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ μ →
    ∀ z : ℕ → Point, z 0 ∈ S →
    (∀ i, z (i+1)=raw a (3*φ) (4*ψ) (Real.sqrt ε) (z i)) →
    ∀ k : ℕ, (k:ℝ)*ε ≤ T → (z k).1.1 ≠ 0 ∧
      |oscArea (z k).1 - Real.exp ((2*(1+8*(ψ-a^2/2)-18*φ^2))*((k:ℝ)*ε))*oscArea (z 0).1|
        ≤ H*Real.sqrt ε := by
  let C := 3*φ
  let d := 4*ψ
  let κ := 2*(1+8*(ψ-a^2/2)-18*φ^2)
  let G := Real.exp (|κ| *T)
  have gp : 0 < G := Real.exp_pos _
  obtain ⟨L,hL,start⟩ := first_step a C d S hs nz
  have lp : 0 < L := by linarith
  obtain ⟨A,μ,hA,hμ,law⟩ := prepared_propagation φ ψ a T (L+1) L hT (by linarith)
  let H := A+G*L+G*|κ| *L
  have Hp : 0 < H := by dsimp [H]; positivity
  refine ⟨H,min μ ((1/L)^2),Hp,lt_min hμ (by positivity),?_⟩
  intro ε he hm z initial next
  let t := Real.sqrt ε
  have tp : 0 < t := Real.sqrt_pos.mpr he
  have small : t ≤ 1/L := Real.sqrt_le_iff.mpr ⟨by positivity,hm.trans (min_le_right ..)⟩
  have tL := (le_div_iff₀ lp).mp small
  have t1 : t ≤ 1 := by nlinarith only [tL,mul_le_mul_of_nonneg_left hL tp.le]
  have t2 := Real.sq_sqrt he.le
  have et : ε ≤ t := by change t^2=ε at t2; nlinarith only [t2,mul_le_mul_of_nonneg_left t1 tp.le]
  let p (i : ℕ) := prepare a t (z (i+1))
  have init : p 0 = enter a C d t (z 0) := by change prepare a t (z (0+1))= _; rw [next,prepare_first a C d tp.ne']
  obtain ⟨nx,entry,st,jump⟩ := start t (z 0) tp.le small initial
  rw [← init] at nx st jump
  have f0 : |oscArea (p 0).1| ≤ L+1 := by
    have tri := abs_add_le (oscArea (p 0).1-oscArea (z 0).1) (oscArea (z 0).1)
    rw [sub_add_cancel] at tri
    linarith only [tri,entry,jump,tL]
  have recurrence (i : ℕ) : p (i+1) = step a C (4*(ψ-a^2/2)) t (p i) := by
    change prepare a t (z ((i+1)+1)) = _
    rw [next,prepare_step a C d tp.ne']
    rw [show d-2*a^2=4*(ψ-a^2/2) by dsimp [d]; ring]
  have allK := law ε he (hm.trans (min_le_left ..)) p nx f0 st recurrence
  intro k hk
  cases k with
  | zero => refine ⟨nz _ initial,?_⟩; simpa using mul_nonneg Hp.le tp.le
  | succ k =>
    have hk0 : (k:ℝ)*ε ≤ T := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) he.le).trans hk
    obtain ⟨nn,err⟩ := allK k hk0
    refine ⟨nn,?_⟩
    let g (j : ℕ) := Real.exp (κ*((j:ℝ)*ε))
    have arg (j : ℕ) (hj : (j:ℝ)*ε ≤ T) : κ*((j:ℝ)*ε) ≤ |κ| *T :=
      (mul_le_mul_of_nonneg_right (le_abs_self κ) (by positivity)).trans (mul_le_mul_of_nonneg_left hj (abs_nonneg _))
    have gg := Real.exp_le_exp.mpr (arg k hk0)
    have gain := quartic_exp_lipschitz (arg (k+1) hk) (arg k hk0)
    have dif : κ*(((k+1:ℕ):ℝ)*ε)-κ*((k:ℝ)*ε)=κ*ε := by push_cast; ring
    rw [dif,abs_mul κ ε,abs_of_pos he] at gain
    have mid := mul_le_mul gg jump (abs_nonneg _) gp.le
    have drift := mul_le_mul gain entry (abs_nonneg _) (by positivity)
    have improve := mul_le_mul_of_nonneg_left et (show 0 ≤ G*|κ| *L from by positivity)
    change |oscArea (p k).1-g k*oscArea (p 0).1| ≤ A*t at err
    change |oscArea (p k).1-g (k+1)*oscArea (z 0).1| ≤ H*t
    let e := oscArea (p k).1-g k*oscArea (p 0).1
    let m := g k*(oscArea (p 0).1-oscArea (z 0).1)
    let last := (g (k+1)-g k)*oscArea (z 0).1
    have me : |m| ≤ G*(L*t) := by simpa [m,abs_mul,abs_of_pos (Real.exp_pos _),g,G] using mid
    have la : |last| ≤ G*(|κ| *ε)*L := by simpa only [last,abs_mul,g,G] using drift
    have eq : oscArea (p k).1-g (k+1)*oscArea (z 0).1 = e+m-last := by dsimp [e,m,last]; ring
    rw [eq]
    dsimp only [H]
    nlinarith only [abs_sub (e+m) last,abs_add_le e m,me,la,err,improve]

#print axioms first_step
#print axioms raw_propagation
end EoS.R5.CoupledPolynomial

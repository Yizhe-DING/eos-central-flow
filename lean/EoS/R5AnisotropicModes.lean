module
public import EoS.R5BalancedPair

public section
noncomputable section
namespace EoS.R5.Anisotropic
open EoS.TwoModeData (Normal Sym frob scale identity)

private lemma outer_ne_pos {S : Sym} (hs : posDef S) {v : Normal} (hv : v ≠ 0) : outer v ≠ S := by
  rintro rfl
  have hn : (-v.2, v.1) ≠ (0 : Normal) := by
    intro h
    apply hv
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    ext <;> simp_all
  have impossible := hs (-v.2, v.1) hn
  dsimp [frob,outer] at impossible
  linarith only [show v.1*v.1*(-v.2 * -v.2)+2*(v.1*v.2)*(-v.2*v.1)+v.2*v.2*(v.1*v.1) = 0 by ring,impossible]

private lemma scale_action (c : ℝ) (M : Sym) (v : Normal) :
    action (scale c M) v = c • action M v := by
  ext <;> dsimp [action,scale] <;> ring

private lemma scale_smul (t : ℝ) (M : Sym) : scale t M = t • M := rfl

theorem mode_of_balanced {K : Op} {S : Sym} (h : Admissible K S) {v : Normal}
    (hv : balanced K S v) : Mode K S v := by
  have rank := outer_ne_pos h.2.2.1 hv.1
  have nonzero : S - outer v ≠ 0 := sub_ne_zero.mpr rank.symm
  have hk : K (S-outer v) ≠ 0 := by
    intro bad
    have hp := h.2.1 _ nonzero
    simp [bad,frob] at hp
  have slope : rate K S v ≠ 0 := by
    simpa [rate,scale_smul] using (smul_ne_zero (by norm_num : (1/2:ℝ) ≠ 0) hk)
  have cancels : action (rate K S v) v = 0 := by rw [rate, scale_action, hv.2, smul_zero]
  refine ⟨hv.1,rank,slope,by simp [scale_smul],?_,?_⟩
  · intro t
    rw [scale_action,cancels,smul_zero]
    refine ⟨hasDerivAt_const _ _,?_⟩
    simpa only [scale_smul, one_smul, id_eq] using
      (hasDerivAt_id t).smul_const (rate K S v)
  · intro T ht
    ext <;> simp [average,outer,smul_eq_mul] <;> field_simp

theorem nonunique_of_pair (pairs : BalancedPairStatement) : NonuniqueStatement := by
  intro K S h
  obtain ⟨v,w,hv,hw,ne⟩ := pairs K S h
  exact ⟨v,w,mode_of_balanced h hv,mode_of_balanced h hw,ne⟩

private def mixed : Op where
  toFun A := (2*A.1+A.2.2,A.2.1,A.1+3*A.2.2)
  map_add' A B := by ext <;> dsimp <;> ring
  map_smul' t A := by ext <;> dsimp <;> ring
  cont := by fun_prop

private lemma mixed_positive (A : Sym) (h : A ≠ 0) : 0 < frob A (mixed A) := by
  rcases A with ⟨a,b,c⟩
  change 0 < a*(2*a+c)+2*b*b+c*(a+3*c)
  by_contra! hz
  have ha : a = 0 := by nlinarith [sq_nonneg (a+c), sq_nonneg b, sq_nonneg c, sq_nonneg a]
  have hb : b = 0 := by subst a; nlinarith [sq_nonneg c,sq_nonneg b]
  have hc : c = 0 := by subst a; subst b; nlinarith [sq_nonneg c]
  exact h (by simp [ha,hb,hc])

private lemma diag_pd (a c : ℝ) (ha : 0 < a) (hc : 0 < c) : posDef (a,0,c) := by
  rintro ⟨u,v⟩ h
  have hn : u ≠ 0 ∨ v ≠ 0 := by by_contra! hh; exact h (by simp [hh.1,hh.2])
  dsimp [frob,outer]
  rcases hn with hu | hv
  · nlinarith [mul_pos ha (sq_pos_of_ne_zero hu), mul_nonneg hc.le (sq_nonneg v)]
  · nlinarith [mul_pos hc (sq_pos_of_ne_zero hv), mul_nonneg ha.le (sq_nonneg u)]

private lemma admissible_mixed : Admissible mixed identity := by
  refine ⟨?_,mixed_positive,diag_pd _ _ (by norm_num) (by norm_num),?_⟩
  · intro A B
    change A.1*(2*B.1+B.2.2)+2*A.2.1*B.2.1+A.2.2*(B.1+3*B.2.2)=_
    dsimp [mixed,frob]
    ring
  · convert diag_pd 3 4 (by norm_num) (by norm_num) using 1
    norm_num [mixed,identity]

theorem mixed_witness : WitnessStatement := by
  refine ⟨mixed,fun _ => rfl,admissible_mixed,by norm_num [mixed,identity],?_,?_⟩
  · apply mode_of_balanced admissible_mixed
    constructor
    · simp
    · generalize he : Real.sqrt (3/ 2:ℝ) = x
      have hx : x*x = 3/2 := by rw [← he, ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2)]
      ext <;> dsimp [mixed,action,identity,outer] <;> rw [hx] <;> ring
  · apply mode_of_balanced admissible_mixed
    constructor
    · simp
    · generalize he : Real.sqrt (4/ 3:ℝ) = x
      have hx : x*x = 4/3 := by rw [← he, ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4/3)]
      ext <;> dsimp [mixed,action,identity,outer] <;> rw [hx] <;> ring

theorem nonunique : NonuniqueStatement := nonunique_of_pair balanced_pair

example : type_of% nonunique = NonuniqueStatement := rfl
#print axioms nonunique
example : type_of% mixed_witness = WitnessStatement := rfl
#print axioms mixed_witness

end EoS.R5.Anisotropic

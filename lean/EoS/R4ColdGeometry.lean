module

public import EoS.R4ColdEnergy
public import EoS.R4Reference
@[expose] public section
noncomputable section
namespace EoS.R4.Cold

open Set
open scoped ContDiff

theorem tube_constants (D : Data) (T : ℝ) (Y : ℝ → ℝ) (hT : 0≤T) (flow : Flow D T Y) :
    ∃ B K ρ : ℝ, 1≤B ∧ 1≤K ∧ 0<ρ ∧ ρ≤1 ∧
    (∀ t∈Icc 0 T, |Y t|+2≤B) ∧
    (∀ z : ℝ, |z|≤B → |cubic D z|≤K ∧ |speed D z|≤K ∧ |slope D z|≤K ∧ |beta D z|≤K ∧ 1/K≤slope D z) ∧
    (∀ z y : ℝ, |z|≤B → |y|≤B →
      |beta D z-beta D y|≤K*|z-y| ∧ |speed D z-speed D y|≤K*|z-y|) ∧
    (∀ t∈Icc 0 T, ∀ z, |z-Y t|≤ρ → 1/K≤beta D z) ∧
    ∀ t e : ℝ, 0≤t → 0≤e → t+e≤T → |Y (t+e)-Y t-e*speed D (Y t)|≤K*e^2 := by
  let I := Icc (0:ℝ) T
  have cy : ContinuousOn Y I := fun t ht => (flow t ht).1.continuousAt.continuousWithinAt
  have cb : ContinuousOn (fun t => beta D (Y t)) I := (beta_smooth D).continuous.comp_continuousOn cy
  have bp (t : ℝ) (ht : t∈I) : 0<beta D (Y t) :=
    div_pos (neg_pos.mpr (flow t ht).2) (slope_pos D _)
  have init : ContinuousOn (fun t => |Y t|+1/beta D (Y t)) I :=
    cy.abs.add (continuousOn_const.div cb (fun t ht => (bp t ht).ne'))
  obtain ⟨C,cC⟩ := isCompact_Icc.bddAbove_image init
  have cpos : 0≤C := by
    have hh := cC (mem_image_of_mem _ (show (0:ℝ)∈I from left_mem_Icc.mpr hT))
    exact (add_nonneg (abs_nonneg _) (one_div_pos.mpr (bp 0 (left_mem_Icc.mpr hT))).le).trans hh
  let B:=C+3
  have b1 : 1≤B := by dsimp [B]; linarith
  let box:=Icc (-B) B
  let F (z : ℝ) := |cubic D z|+|speed D z|+|slope D z|+|beta D z|+1/slope D z
  have sc : Continuous F := by unfold F; fun_prop (disch := intros z;exact (slope_pos D z).ne')
  obtain ⟨C₀,c₀⟩ := (isCompact_Icc : IsCompact box).bddAbove_image sc.continuousOn
  obtain ⟨Lb,lb⟩ := (beta_smooth D).contDiffOn.exists_lipschitzOnWith (by simp) (convex_Icc (-B) B) isCompact_Icc
  obtain ⟨Ls,ls⟩ := (speed_smooth D).contDiffOn.exists_lipschitzOnWith (by simp) (convex_Icc (-B) B) isCompact_Icc
  obtain ⟨O,hO,ref⟩ := reference_estimate (M:=0) hT flow
  let K := 4*(B+|C₀|+Lb+Ls+O)
  have allK : 1≤K ∧ C₀≤K ∧ 2*B≤K ∧ (Lb:ℝ)≤K ∧ (Ls:ℝ)≤K ∧ O≤K := by
    dsimp [K]
    have abs := abs_nonneg C₀
    have hh := le_abs_self C₀
    have hb := Lb.coe_nonneg
    have hs := Ls.coe_nonneg
    constructor <;> (try constructor) <;> (try constructor) <;> (try constructor) <;> (try constructor) <;> linarith
  obtain ⟨k1,k0,kb,kb',ks,ko⟩ := allK
  have kp : 0<K := by linarith
  have bpos : 0<B := by linarith
  let ρ := min 1 (1/(2*B*K))
  have rp : 0<ρ := lt_min zero_lt_one (by positivity)
  have path (t : ℝ) (ht : t∈I) : |Y t|+2≤B ∧ 1/B≤beta D (Y t) := by
    have hh := cC (mem_image_of_mem _ ht)
    change |Y t|+1/beta D (Y t) ≤ C at hh
    have bb := bp t ht
    have ib : 1/beta D (Y t) ≤ B := by dsimp [B]; linarith only [hh,abs_nonneg (Y t)]
    have rev := (div_le_iff₀ bb).mp ib
    exact ⟨by dsimp [B]; linarith [one_div_pos.mpr bb],(div_le_iff₀ bpos).mpr (by linarith only [rev])⟩
  have lp (z y : ℝ) (hz : |z|≤B) (hy : |y|≤B) :
      |beta D z-beta D y|≤K*|z-y| ∧ |speed D z-speed D y|≤K*|z-y| := by
    exact ⟨(lb.norm_sub_le (abs_le.mp hz) (abs_le.mp hy)).trans (mul_le_mul_of_nonneg_right kb' (abs_nonneg _)),
      (ls.norm_sub_le (abs_le.mp hz) (abs_le.mp hy)).trans (mul_le_mul_of_nonneg_right ks (abs_nonneg _))⟩
  refine ⟨B,K,ρ,b1,k1,rp,min_le_left _ _,fun t h => (path t h).1,?_,lp,?_,?_⟩
  · intro z hz
    have fr := (c₀ (mem_image_of_mem F (show z∈box from abs_le.mp hz))).trans k0
    dsimp only [F] at fr
    have az := abs_nonneg (cubic D z)
    have av := abs_nonneg (speed D z)
    have aa := abs_nonneg (slope D z)
    have ab := abs_nonneg (beta D z)
    have ia := one_div_pos.mpr (slope_pos D z)
    have rel := (div_le_iff₀ (slope_pos D z)).mp (show 1/slope D z≤K by linarith)
    exact ⟨by linarith,by linarith,by linarith,by linarith,(div_le_iff₀ kp).mpr (by linarith only [rel])⟩
  · intro t ht z hz
    obtain ⟨yc,blo⟩ := path t ht
    have zb : |z|≤B := by
      have hh := abs_add_le (z-Y t) (Y t)
      rw [sub_add_cancel] at hh
      linarith only [hh,yc,hz,hz.trans (min_le_left _ _)]
    have estimate := (lp z (Y t) zb (by linarith)).1
    have err := mul_le_mul_of_nonneg_left (hz.trans (min_le_right _ _)) kp.le
    have eqn : K*(1/(2*B*K))=1/(2*B) := by field_simp
    rw [eqn] at err
    have low := (abs_le.mp (estimate.trans err)).1
    have rev := one_div_le_one_div_of_le (show 0<2*B by positivity) kb
    have eq : 1/B-1/(2*B)=1/(2*B) := by field_simp;ring
    linarith only [low,blo,rev,eq]
  · intro t e ht he endT
    have hh := (ref 0 (by simp) t e ht he endT).1
    have c := (le_max_left _ _ : ‖(refPath D Y 0 (t+e)-refPath D Y 0 t - e • rhs D (refPath D Y 0 t)).1‖ ≤
      ‖refPath D Y 0 (t+e)-refPath D Y 0 t - e • rhs D (refPath D Y 0 t)‖).trans hh
    exact c.trans (mul_le_mul_of_nonneg_right ko (sq_nonneg _))

end EoS.R4.Cold

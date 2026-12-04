module

public import EoS.R4MatchedStatement
public import EoS.R4Witnesses

@[expose] public section
noncomputable section
namespace EoS.R4
open scoped ContDiff

theorem matched : MatchedStatement := by
  intro D h φ ψ B z
  have ha := slope_pos D z
  have dh : normalH D z= -slope D z := by
    unfold normalH slope
    rw [h]; exact ((dr_line (D.smoothS.differentiable (by simp)) 0 z).neg.deriv.trans
      (congrArg Neg.neg (dr_line (D.smoothS.differentiable (by simp)) 0 z).deriv.symm))
  have dhh : rr D.h z= -rr D.s z := by
    let f (r : ℝ) := D.s (r,z)
    have sm : ContDiff ℝ ∞ f := D.smoothS.comp (contDiff_id.prodMk contDiff_const)
    have df : Differentiable ℝ f := sm.differentiable (by simp)
    have dd := (contDiff_infty_iff_deriv.mp sm).2.differentiable (by simp)
    unfold rr; rw [h]
    change deriv (deriv (-f)) 0 = -deriv (deriv f) 0
    rw [funext fun r => (df r).hasDerivAt.neg.deriv]
    exact (dd 0).hasDerivAt.neg.deriv
  have dz : speed D z=0 := by
    have H : (fun w : ℝ => D.h (0,w))=fun _ => -2 := by funext w; simp [h,D.sheet]
    simp [speed,H]
  refine ⟨dh ▸ neg_lt_zero.mpr ha,dz,?_,?_⟩
  · unfold kappa; rw [dh,dhh,dz,φ,ψ]; simp; field_simp; ring
  intro ε x _ hx
  have L (p r w : ℝ) : loss D ε p r w=D.s (r,w)*(p^2/2-ε) := by
    simp [loss,h,φ,ψ,B]; ring
  have ret (y : ℝ) (hy : y^2=2*ε) : gd D ε ⟨y,0,z⟩=⟨-y,0,z⟩ := by
    have face (r w : ℝ) : loss D ε y r w=0 := by rw [L,hy]; ring
    let d := (((hasDerivAt_id y).pow 2).div_const 2).sub_const ε
    have dx : HasDerivAt (fun t => loss D ε t 0 z) (2*y) y := by
      simp_rw [L,D.sheet]
      have H : HasDerivAt (fun X : ℝ => 2*(X^2/2-ε)) (2*(2*y^(2-1)*1/2)) y := d.const_mul 2
      convert H using 1; ring
    have ff : loss D ε y 0=fun _ => 0 := funext (face 0)
    unfold gd
    simp only [dx.deriv,ff,face,deriv_const,sub_zero]
    congr 1; ring
  exact ⟨ret x hx,by simpa using ret (-x) (by rwa [neg_sq])⟩

theorem matched_instance : confMember.h= -confMember.s ∧ confMember.φ=0 ∧ confMember.ψ=0 ∧ confMember.B=0 :=
  ⟨rfl,rfl,rfl,rfl⟩

end EoS.R4

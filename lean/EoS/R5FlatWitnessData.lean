module

public import EoS.R5FlatWitnessJets

@[expose] public section
noncomputable section
namespace EoS.R5.Flat.Witness
open scoped ContDiff

@[local simp] private theorem unit_w (y : Vec 2) : ‖stableOne y‖ = 1 := by
  have h := frame_ww y
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith only [h, norm_nonneg (stableOne y)]
@[local simp] private theorem unit_u : ‖stableTwo‖ = 1 := by
  have h := frame_uu
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith only [h, norm_nonneg stableTwo]

theorem frame_norm_sq (y : Vec 2) (ξ : Vec 3) : ‖ξ‖^2 =
    (inner ℝ (axis y) ξ)^2+(inner ℝ (stableOne y) ξ)^2+(inner ℝ stableTwo ξ)^2 := by
  calc
    ‖ξ‖^2 = inner ℝ ξ ξ := (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ (inner ℝ (axis y) ξ • axis y + inner ℝ (stableOne y) ξ • stableOne y +
                    inner ℝ stableTwo ξ • stableTwo) ξ := congrArg (fun x => inner ℝ x ξ) (frame_coordinates y ξ).symm
    _ = _ := by simp [inner_add_left,real_inner_smul_left,pow_two]

def flatData (p : ℝ) : Data 2 2 where
  g := potential p
  h := tilt
  openSet := Metric.ball 0 (1/16)
  isOpen := Metric.isOpen_ball
  smoothG := potential_smooth p
  smoothH := tilt_smooth
  s := sharp
  smoothS := (show ContDiff ℝ ∞ sharp by unfold sharp; fun_prop).contDiffOn
  v := axis
  gap := 1/2
  gap_pos := by norm_num
  gap_le_one := by norm_num
  flat := by
    intro y _
    refine ⟨by simp [potential],?_⟩
    ext i
    change fderiv ℝ (fun v => potential p (y,v)) 0 (EuclideanSpace.single i 1) = 0
    simp [normal_derivative]
  unit := fun y _ => axis_unit y
  eig := by intro y _; simp [actual_block]
  top_sep := fun y _ => by linarith [witness_sharp_lower y]
  stable := by
    intro y _ w hw
    rw [frame_norm_sq y w,actual_block]
    simp [hw,inner_add_left,real_inner_smul_left]
    constructor <;> nlinarith only [sq_nonneg (inner ℝ (stableOne y) w),sq_nonneg (inner ℝ stableTwo w)]

theorem stable_eigenvalues (p : ℝ) (y : Vec 2) :
    normalBlock (potential p) y (stableOne y) = (1/2:ℝ) • stableOne y ∧
    normalBlock (potential p) y stableTwo = (3/2:ℝ) • stableTwo := by
  simp [actual_block]

theorem flat_phi (p : ℝ) : phi (flatData p) 0 = 1/10 := by
  unfold phi
  rw [actual_cubic p (flatData p) rfl rfl]
  change inner ℝ _ (axis 0) / 6 = _
  simp only [inner_add_left,real_inner_smul_left]
  norm_num [frame_aa (0:Vec 2),frame_aw (0:Vec 2),frame_wa (0:Vec 2),frame_ww (0:Vec 2),frame_au (0:Vec 2),frame_ua (0:Vec 2),frame_wu (0:Vec 2),frame_uw (0:Vec 2),frame_uu,unit_w,unit_u,axis_unit]

theorem flat_couplings (p : ℝ) :
    inner ℝ (cubicVector (flatData p) 0) (stableOne 0) / 2 = 1/8 ∧
    inner ℝ (cubicVector (flatData p) 0) stableTwo / 2 = 1/8 := by
  rw [actual_cubic p (flatData p) rfl rfl]
  simp only [inner_add_left,real_inner_smul_left]
  norm_num [frame_aa (0:Vec 2),frame_aw (0:Vec 2),frame_wa (0:Vec 2),frame_ww (0:Vec 2),frame_au (0:Vec 2),frame_ua (0:Vec 2),frame_wu (0:Vec 2),frame_uw (0:Vec 2),frame_uu,unit_w,unit_u,axis_unit]
  rw [unit_w 0,unit_u]
  norm_num

theorem flat_drives : let H := grad (fun ξ => tilt (0,ξ)) 0
    inner ℝ H (axis 0) = 1 ∧ inner ℝ H (stableOne 0) = 1 ∧ inner ℝ H stableTwo = 2 := by
  dsimp only
  rw [actual_drive]
  simp only [inner_add_left,real_inner_smul_left]
  norm_num [frame_aa (0:Vec 2),frame_aw (0:Vec 2),frame_wa (0:Vec 2),frame_ww (0:Vec 2),frame_au (0:Vec 2),frame_ua (0:Vec 2),frame_wu (0:Vec 2),frame_uw (0:Vec 2),frame_uu,unit_w,unit_u,axis_unit]
  rw [axis_unit 0,unit_w 0,unit_u]
  simp

private theorem actual_block_injective (p : ℝ) (y : Vec 2) :
    Function.Injective (normalBlock (potential p) y) := by
  intro z w eqn
  have hn : sharp y ≠ 0 := by linarith [witness_sharp_lower y]
  have get (t : Vec 3) := congrArg (inner ℝ t) eqn
  have ha := get (axis y)
  have hw := get (stableOne y)
  have hu := get stableTwo
  simp [actual_block,inner_add_right,real_inner_smul_right,hn] at ha hw hu
  calc
    z = _ := (frame_coordinates y z).symm
    _ = w := by rw [ha,hw,hu,frame_coordinates]

theorem flat_psi_effective (p : ℝ) : psiEff (flatData p) 0 = p-1/48 := by
  let w := stableOne (0:Vec 2)
  let u := stableTwo
  let a := (1/8:ℝ) • w + (1/8:ℝ) • u
  let pre := (1/4:ℝ) • w + (1/12:ℝ) • u
  have ha : (1/2:ℝ) • perp (flatData p) 0 (cubicVector (flatData p) 0) = a := by
    rw [actual_cubic p (flatData p) rfl rfl]
    change (1/2:ℝ) • (_ - inner ℝ (axis 0) _ • axis 0) = _
    norm_num [inner_add_right,real_inner_smul_right,a,w,u]
    module
  have hb : normalBlock (potential p) 0 pre = a := by
    rw [actual_block]
    norm_num [pre,a,w,u,inner_add_right,real_inner_smul_right]
  have hinv : Function.invFun (normalBlock (potential p) 0) a = pre :=
    hb ▸ (Function.leftInverse_invFun (actual_block_injective p 0) pre)
  change (deriv^[4] (fun t : ℝ => potential p (0,t • axis 0))) 0 / 24 -
    inner ℝ _ (Function.invFun (normalBlock (potential p) 0) _) / 2 = _
  rw [actual_fourth,ha,hinv]
  simp only [a,pre,w,u,inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right]
  norm_num [frame_ww (0:Vec 2),frame_uw (0:Vec 2),frame_wu (0:Vec 2),frame_uu,unit_w,unit_u]
  rw [unit_w 0,unit_u]
  ring

theorem flat_entry (p ε E : ℝ) (he : 0 < ε) : Entry (flatData p) 1 ε E 0 (seed ε E) := by
  let v := axis (0:Vec 2)
  let w := stableOne (0:Vec 2)
  let a := Real.sqrt ε * Real.exp (-E) - ε/2
  have hs : sharp 0 = 2 := by norm_num [sharp]
  have hu : ‖w‖ = 1 := by
    have H := frame_ww (0:Vec 2)
    rw [real_inner_self_eq_norm_sq] at H
    change ‖stableOne 0‖ = 1
    nlinarith only [H,norm_nonneg (stableOne 0)]
  have hx : inner ℝ v (a • v + (ε/2) • w) = a := by
    simp [v,w,inner_add_right,real_inner_smul_right]
  refine ⟨(show (0:Vec 2) ∈ Metric.ball 0 (1/16:ℝ) from Metric.mem_ball_self (by norm_num)),by simp [seed],?_,?_⟩
  · change ‖a • v + (ε/2) • w - inner ℝ v (a • v + (ε/2) • w) • v‖ ≤ 1*ε
    rw [hx,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),hu]
    linarith
  · change |inner ℝ v (a • v + (ε/2) • w) + ε*inner ℝ v (grad (fun ξ => tilt (0,ξ)) 0)/sharp 0| = _
    rw [hx,hs,actual_drive]
    simp [v,inner_add_right,real_inner_smul_right,a,abs_of_pos (mul_pos (Real.sqrt_pos.mpr he) (Real.exp_pos _))]

#print axioms flatData
#print axioms stable_eigenvalues
#print axioms flat_phi
#print axioms flat_couplings
#print axioms flat_drives
#print axioms flat_psi_effective
#print axioms flat_entry

end EoS.R5.Flat.Witness

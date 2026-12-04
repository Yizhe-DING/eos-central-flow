module

public import EoS.R5FlatWitnessData
public import EoS.R5FlatWitnessTangent
public import EoS.R5FlatFlow

public section
noncomputable section
namespace EoS.R5.Flat.Witness

private theorem hess_normal_origin (p : ℝ) :
    hess (flatData p).s 0 (vec2 1 0) (vec2 1 0) = 2 := by
  change hess sharp _ _ _ = _
  rw [chart_hessian_sharp]
  norm_num [vec2]

private theorem hess_tangent_origin (p : ℝ) :
    hess (flatData p).s 0 (vec2 0 1) (vec2 0 1) = 2 := by
  change hess sharp _ _ _ = _
  rw [chart_hessian_sharp]
  norm_num [vec2]

private theorem hess_tilt_origin (p : ℝ) :
    hess (hV (flatData p)) 0 (vec2 1 0) (vec2 1 0) = 1 := by
  rw [chart_hessian_tilt (flatData p) rfl]
  norm_num [vec2]

theorem flat_kappa (p : ℝ) : kappa (flatData p) 0 = 16*p-52/75 := by
  obtain ⟨sg,sl,sigma,_⟩ := chart_origin (flatData p) rfl rfl
  simp only [kappa,sl,inv_one,one_smul,sg,sigma,flat_psi_effective,flat_phi]
  rw [hess_normal_origin,hess_tilt_origin,chart_transport (flatData p) rfl rfl]
  ring

theorem flat_witness : FlatWitnessStatement := by
  intro p hp
  let D := flatData p
  have nn : 0 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  obtain ⟨sg,sl,sigma,vel⟩ := chart_origin D rfl rfl
  have arc := exists_flow_arc D 0 (show (0:Vec 2) ∈ Metric.ball 0 (1/16:ℝ) from
    Metric.mem_ball_self (by norm_num)) (by change sharp 0 = 2; norm_num [sharp])
    (by rw [sl]; norm_num) (by rw [sigma]; norm_num)
  obtain ⟨w,u⟩ := flat_couplings p
  refine ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,potential_valley p nn,stable_eigenvalues p,
    frame_derivative_origin,flat_phi p,flat_psi_effective p,w,u,flat_drives,sg,sigma,vel,
    hess_normal_origin p,hess_tangent_origin p,hess_tilt_origin p,chart_transport D rfl rfl,
    flat_kappa p,?_,?_,arc,fun ε E he _ => flat_entry p ε E he⟩
  · intro hp
    change kappa (flatData p) 0 < 0
    rw [flat_kappa,hp]; norm_num
  · intro hp
    change 0 < kappa (flatData p) 0
    rw [flat_kappa,hp]; norm_num

example : type_of% flat_witness = FlatWitnessStatement := rfl
#print axioms flat_kappa
#print axioms flat_witness

end EoS.R5.Flat.Witness

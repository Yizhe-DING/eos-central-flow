module
public import EoS.R5FermiSphereWitnessStatement
public import EoS.R5FermiSphereMetric
public import EoS.R5FermiLocalTube
public import EoS.R5RobustFlowExistence

/-! Goal: the numerical unit sphere as an actual FermiCore.Data on a positive
hemisphere chart, with a nonstationary center. Progress: assembling the
cutoff potentials, geometric fields and flow. Next: frozen type regression. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.SphereWitness
open Flat (Vec Pt)
open Flat.Witness (vec2 vec3)
open Set Filter
open scoped ContDiff Topology

theorem sphere_witness : Statement := by
  have at0 : sharp 0 = 2 := by norm_num [sharp,sphere_zero,vec3]
  let V := {y : Vec 2 | 0<sphere y 0 ∧ 1<sharp y}
  have nhd : V ∈ 𝓝 0 := by
    have g : ContinuousAt (fun y : Vec 2 => sphere y 0) 0 := ((coord (n:=3) 0).continuous.comp smooth_sphere.continuous).continuousAt
    have z : (0 : ℝ)<sphere 0 0 := by norm_num [sphere_zero,vec3]
    exact (g.tendsto.eventually (eventually_gt_nhds z)).and
      (smooth_sharp.continuous.continuousAt.tendsto.eventually (eventually_gt_nhds (show 1<sharp 0 by rw [at0]; norm_num)))
  obtain ⟨L,hL⟩ := tube_equiv
  obtain ⟨U,op,y0,sub,r,hr,small,e,src,ef,rev⟩ := local_tube_lt tube smooth_tube L hL V nhd (1/4) (by norm_num)
  have ray {p : Pt 2 0} (hp : p∈e.source) : tube p ≠ 0 ∧ lossG (tube p) = quadratic p ∧ lossH (tube p) = tilt p.1 := by
    rw [src] at hp
    have hb : dist p.2 0 < r := hp.2
    rw [dist_zero_right] at hb
    exact radial_pull p (hb.trans small)
  have nz {z : Vec 3} (hz : z∈e.target) : z≠0 := by
    have h := (ray (e.map_target hz)).1
    rwa [← ef,e.right_inv hz] at h
  let D : Data 2 0 3 := {
    flat := flatData U op (fun y hy => (sub hy).2)
    metric := metric U
    gamma := sphere
    frame := frame
    gamma_smooth := smooth_sphere.contDiffOn
    frame_smooth := smooth_frame.contDiffOn
    orthogonal := by intro y _ u v; change inner ℝ _ (v 0 • sphere y) = _; rw [real_inner_smul_right,tangent_normal,mul_zero]
    induced := by intro y _ u v; exact (pairing U y u v).trans (conformal y u v).symm
    chart := e
    radius := r
    radius_pos := hr
    source_eq := src
    chart_eq := by intro p _; rw [ef]; change (1+p.2 0) • sphere p.1 = sphere p.1 + p.2 0 • sphere p.1; rw [add_smul,one_smul]
    inverse_smooth := rev
    g := lossG
    h := lossH
    g_smooth := fun _ hz => (smooth_losses (nz hz)).1.contDiffWithinAt
    h_smooth := fun _ hz => (smooth_losses (nz hz)).2.contDiffWithinAt
    pull_g := by intro p hp; rw [ef]; exact (ray hp).2.1
    pull_h := by intro p hp; rw [ef]; exact (ray hp).2.2 }
  let R := Cone.reference (asCone D)
  obtain ⟨slope0,sigma0,velocity⟩ := physical_origin R rfl rfl rfl
  have field : Robust.flowField R 0 ≠ 0 := by
    rw [velocity]; intro h
    have H := congrArg (fun z : Vec 2 => z 0) h; norm_num [vec2] at H
  obtain ⟨T,Y,hT,start,flow⟩ := Robust.exists_flow_arc R 0 y0 at0 (by rw [slope0]; norm_num) (by rw [sigma0]; norm_num)
  refine ⟨D,cutoff,cutoff.contDiff,fun _ => cutoff_zero,fun _ => cutoff_one,fun _ => ⟨rfl,rfl⟩,?_,T,Y,hT,?_,?_,?_,?_,flow⟩
  · intro y hy; exact ⟨unit_sphere y,(sub hy).1,fun _ => rfl⟩
  · rw [start]; exact sphere_zero
  · rw [start]; exact metric_ne_id U
  · rw [start]; exact ⟨east,hessian_diff U⟩
  · simpa [start] using field

example : Statement := sphere_witness
#print axioms sphere_witness

end EoS.R5.FermiCore.SphereWitness

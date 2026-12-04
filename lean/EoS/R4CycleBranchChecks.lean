module

public import EoS.R4CycleLinear

@[expose] public section
noncomputable section
namespace EoS.R4.Branch

example : type_of% branch = CycleBranchStatement := rfl
example : type_of% cycle_linear = CycleLinearStatement := rfl

theorem poly_slope (d r : ℝ) :
    deriv (fun v : ℝ => 2+v+d*v^2/2) r=1+d*r := by
  let X := hasDerivAt_id r
  have H := (X.const_add 2).add (((X.pow 2).const_mul d).div_const 2)
  change deriv (fun v : ℝ => 2+v+d*v^2/2) r=_
  have H' : HasDerivAt (fun v : ℝ => 2+v+d*v^2/2) _ r := H
  rw [H'.deriv]; simp; ring

def witness (d φ : ℝ) : Data where
  s p := 2+p.1+d*p.1^2/2
  φ _ := φ
  ψ _ := 0
  B _ := 0
  h p := -p.1
  smoothS := by fun_prop
  smoothPhi := contDiff_const
  smoothPsi := contDiff_const
  smoothB := contDiff_const
  smoothH := by fun_prop
  sheet := by simp
  slopeBounds := ⟨1,1,by norm_num,fun _ => by rw [poly_slope]; simp⟩

theorem witness_data (d φ : ℝ) : OneDim (witness d φ) ∧ normalH (witness d φ) 0<0 ∧
    kappa (witness d φ) 0 = 2*(1-d/2-18*φ^2) := by
  have ds : (fun r : ℝ => deriv (fun v : ℝ => 2+v+d*v^2/2) r)=(fun r => 1+d*r) := funext (poly_slope d)
  have dn := (hasDerivAt_id (0:ℝ)).neg.deriv
  have dds : deriv (fun v : ℝ => 1+d*v) 0=d*1 := (((hasDerivAt_id (0:ℝ)).const_mul d).const_add 1).deriv
  have H : (deriv (fun r : ℝ => -r))=fun _ => -1 := funext fun r => (hasDerivAt_id r).neg.deriv
  constructor
  · intro ε x r z; rfl
  change deriv (fun r : ℝ => -r) 0<0 ∧ _
  rw [H]; refine ⟨by norm_num,?_⟩
  unfold kappa rr normalH speed slope witness
  simp only [ds,poly_slope,H,deriv_const,dds]
  ring

theorem witnesses : ∃ Dp Dn Dc : Data,
    (OneDim Dp ∧ normalH Dp 0<0 ∧ kappa Dp 0=2) ∧
    (OneDim Dn ∧ normalH Dn 0<0 ∧ kappa Dn 0= -1) ∧
    (OneDim Dc ∧ normalH Dc 0<0 ∧ kappa Dc 0= -2 ∧ Dc.φ (0,0)≠0) := by
  refine ⟨witness 0 0,witness 3 0,witness 0 (1/3),?_,?_,?_⟩
  · simpa using witness_data 0 0
  · obtain ⟨a,b,c⟩ := witness_data 3 0; exact ⟨a,b,by norm_num at c; exact c⟩
  · obtain ⟨a,b,c⟩ := witness_data 0 (1/3); exact ⟨a,b,by norm_num at c; exact c,by norm_num [witness]⟩

#print axioms branch
#print axioms cycle_linear
#print axioms det_limit
#print axioms witnesses

end EoS.R4.Branch

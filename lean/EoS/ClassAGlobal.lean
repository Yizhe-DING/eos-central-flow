module

public import EoS.ClassAGlobalStatement
public import EoS.ClassACoupled
public import EoS.CoupledSeedR2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace EoS.Realization
open scoped ContDiff
open EoS.Coupled (Point)
open EoS.ClassA (budget q)
open Set Filter Topology

private theorem local_step {D : Coupled.Coeff} (G : Loss D) (ε : ℝ) (p : Point)
    (hx : |p.x| < 1/8) (hy : |p.y| < 1/8) : step G ε p = Coupled.step D ε p := by
  have eqn (x y z : ℝ) (hh : |x| < 1/8) (hi : |y| < 1/8) :
      perturbed G ε x y z = Coupled.loss D ε x y z := by
    rw [perturbed,G.localForm _ _ _ hh hi]
    simp [Coupled.loss]
  have xeq : (fun v => perturbed G ε v p.y p.z) =ᶠ[𝓝 p.x] (fun v => Coupled.loss D ε v p.y p.z) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const hx] with v hv
    exact eqn _ _ _ hv hy
  have yeq : (fun v => perturbed G ε p.x v p.z) =ᶠ[𝓝 p.y] (fun v => Coupled.loss D ε p.x v p.z) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const hy] with v hv
    exact eqn _ _ _ hx hv
  have zeq : perturbed G ε p.x p.y = Coupled.loss D ε p.x p.y := funext fun _ => eqn _ _ _ hx hy
  simp only [step,Coupled.step,xeq.deriv_eq,yeq.deriv_eq,zeq]

theorem global_transfer : GlobalTransferStatement := by
  intro D G T M ε p ht hm he hx hi hs
  have hB : 0 ≤ budget T M := by unfold budget; positivity
  have hR : Real.sqrt (ε*budget T M) < 1/8 := by
    apply (Real.sqrt_lt' (by norm_num)).mpr; linarith
  have bound := (Coupled.coupled_tracking D T M ε p ht hm he hx hi hs).1
  have same (k : ℕ) (hk : k*ε ≤ T) : orbit G ε p k = Coupled.orbit D ε p k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk0 : (k:ℝ)*ε ≤ T := by push_cast at hk; linarith
      have hb := bound k hk0
      rw [orbit,Coupled.orbit,ih hk0]
      exact local_step G ε _ (hb.2.1.trans_lt hR) (hb.2.2.1.trans_lt hR)
  refine ⟨same,?_⟩
  intro S ha hpsi k hk
  rw [same k hk]
  have proj (n : ℕ) : ((Coupled.orbit D ε p n).x,(Coupled.orbit D ε p n).y) =
      ClassA.orbit S ε p.x p.y n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let P := Coupled.orbit D ε p n
      have cf : (Coupled.slice D P.z).psi = S.psi := funext fun v => hpsi v P.z
      have ca : (Coupled.slice D P.z).a = S.a := ha
      change ((Coupled.step D ε P).x, (Coupled.step D ε P).y) = ClassA.step S ε _
      rw [Coupled.step_eq,← ih]
      change ClassA.step (Coupled.slice D P.z) ε (P.x,P.y) = ClassA.step S ε (P.x,P.y)
      simp only [ClassA.step_eq,cf,ca]
  exact proj k

def gate (t : ℝ) := Real.smoothTransition (2-16*t^2)

theorem gate_small {t : ℝ} (ht : |t|<1/8) : gate t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have := mul_self_le_mul_self (abs_nonneg t) ht.le
  nlinarith only [this,sq_abs t]

theorem gate_support {t : ℝ} (ht : gate t ≠ 0) : |t| ≤ 1/2 := by
  by_contra! h
  apply ht
  apply Real.smoothTransition.zero_of_nonpos
  have hb := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) h.le
  nlinarith only [hb,sq_abs t]

theorem local_nonnegative (D : Coupled.Coeff) {x y : ℝ} (z : ℝ)
    (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) : 0 ≤ Coupled.loss D 0 x y z := by
  let f (v : ℝ) := Coupled.loss D 0 v y z
  let m (v : ℝ) := y+D.a*v+v^2*(4*D.psi v z+v*deriv (fun t => D.psi t z) v)
  have f0 : f 0=0 := by simp [f,Coupled.loss]
  have df : Differentiable ℝ f := by
    have d : Differentiable ℝ (fun v => D.psi v z) := (Coupled.slice D z).smooth.differentiable (by simp)
    dsimp [f,Coupled.loss]; fun_prop
  have dx (v : ℝ) : deriv f v = (2+m v)*v := by
    have d := congrArg Point.x (Coupled.step_eq D 0 ⟨v,y,z⟩)
    change v - deriv f v = (ClassA.step (Coupled.slice D z) 0 (v,y)).1 at d
    rw [ClassA.step_eq] at d
    dsimp [Coupled.slice] at d
    dsimp [m]; linarith
  have positive (v : ℝ) (hv : |v| ≤ 1/2) : 0 ≤ 2+m v := by
    have hv2 : v^2 ≤ 1/4 := by nlinarith only [mul_self_le_mul_self (abs_nonneg _) hv,sq_abs v]
    have ha : |D.a*v| ≤ 1/2 := by rw [abs_mul]; simpa using mul_le_mul D.cubic hv (abs_nonneg _) zero_le_one
    have hr := D.remainder v z (by linarith)
    have hprod := mul_le_mul_of_nonneg_left (abs_le.mp hr).1 (sq_nonneg v)
    dsimp [m]; nlinarith only [hprod,hv2,(abs_le.mp hy).1,(abs_le.mp ha).1]
  change 0 ≤ f x
  rw [←f0]
  by_cases h : 0 ≤ x
  · have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) df.continuous.continuousOn df.differentiableOn
    apply hm _ (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    intro v hv
    have H := interior_subset hv
    rw [dx]
    exact mul_nonneg (positive v (abs_le.mpr ⟨by linarith [H.1],H.2.trans (abs_le.mp hx).2⟩)) H.1
  · have hm := antitoneOn_of_deriv_nonpos (convex_Icc x 0) df.continuous.continuousOn df.differentiableOn
    apply hm _ (left_mem_Icc.mpr (le_of_not_ge h)) (right_mem_Icc.mpr (le_of_not_ge h)) (le_of_not_ge h)
    intro v hv
    have H := interior_subset hv
    rw [dx]
    exact mul_nonpos_of_nonneg_of_nonpos (positive v (abs_le.mpr ⟨(abs_le.mp hx).1.trans H.1,by linarith [H.2]⟩)) H.2

/-- Every local coefficient function has a smooth, globally nonnegative
realization. The interpolation uses a quadratic away from the tube. -/
def extend (D : Coupled.Coeff) : Loss D where
  g x y z := (gate x*gate y)*Coupled.loss D 0 x y z + (1-gate x*gate y)*x^2
  smooth := by
    have ggate : ContDiff ℝ ∞ gate := (@Real.smoothTransition.contDiff ⊤).comp (by fun_prop)
    have ps : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => D.psi p.1.1 p.2) :=
      D.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    unfold Coupled.loss
    fun_prop
  nonnegative x y z := by
    have c0 := mul_nonneg (Real.smoothTransition.nonneg (2-16*x^2)) (Real.smoothTransition.nonneg (2-16*y^2))
    have c1 : gate x*gate y ≤ 1 := by
      simpa [gate] using mul_le_mul (Real.smoothTransition.le_one (2-16*x^2)) (Real.smoothTransition.le_one (2-16*y^2))
        (Real.smoothTransition.nonneg _) zero_le_one
    by_cases h : gate x*gate y = 0
    · simp [h,sq_nonneg]
    · have xx : gate x ≠ 0 := left_ne_zero_of_mul h
      have yy : gate y ≠ 0 := right_ne_zero_of_mul h
      exact add_nonneg (mul_nonneg c0 (local_nonnegative D z (gate_support xx) (gate_support yy)))
        (mul_nonneg (sub_nonneg.mpr c1) (sq_nonneg _))
  valley y z := by simp [Coupled.loss]
  localForm x y z hx hy := by simp [gate_small hx,gate_small hy]

/-- The extension can remain exactly quadratic in x. -/
def pureCoeff : Coupled.Coeff where
  a := 0
  psi := fun _ _ => 0
  smooth := by unfold Function.uncurry; fun_prop
  cubic := by norm_num
  remainder := by simp
  tangential := by simp

def pureQuadratic : Loss pureCoeff where
  g x y _ := (2+gate y*y)*x^2/2
  smooth := by
    have gg : ContDiff ℝ ∞ gate := (@Real.smoothTransition.contDiff ⊤).comp (by fun_prop)
    fun_prop
  nonnegative x y z := by
    by_cases h : gate y=0
    · simp [h,sq_nonneg]
    · have h1 := gate_support h
      have hh : |gate y*y| ≤ 1/2 := by
        rw [abs_mul,abs_of_nonneg (show 0≤gate y from Real.smoothTransition.nonneg _)]
        simpa [gate] using mul_le_mul (Real.smoothTransition.le_one _) h1 (abs_nonneg y) zero_le_one
      have plus : 0 ≤ 2+gate y*y := by linarith [(abs_le.mp hh).1]
      positivity
  valley := by simp
  localForm x y z hx hy := by simp [gate_small hy,Coupled.loss,pureCoeff]

/-- Every allowed cubic coefficient admits a global, two-way-coupled loss. -/
def cubicFamily (a : ℝ) (ha : |a| ≤ 1) : Coupled.Coeff :=
  { Coupled.exampleCoeff with a := a, cubic := ha }

def cubicRealization (a : ℝ) (ha : |a| ≤ 1) : Loss (cubicFamily a ha) :=
  extend (cubicFamily a ha)

theorem transfer_witness (T : ℝ) (ht : 0≤T) :
    ∃ ε x : ℝ, 0<ε ∧ x≠0 ∧
      (0:ℝ)^2/ε+q ε x+|Real.log (q ε x)|≤1 ∧ ε*budget T 1≤1/65536 ∧
      ∀ k : ℕ, k*ε ≤ T → orbit (extend Coupled.exampleCoeff) ε ⟨x,0,0⟩ k =
        Coupled.orbit Coupled.exampleCoeff ε ⟨x,0,0⟩ k := by
  obtain ⟨ε,x,he,hx,hi,hs,_⟩ := ClassA.boundary_witness T ht
  exact ⟨ε,x,he,hx,hi,hs,(global_transfer _ _ T 1 ε ⟨x,0,0⟩ ht (by norm_num) he hx hi hs).1⟩

/-- The matching seed–position bounds for GD on globally minimizing losses. -/
theorem seed_positions (D : Coupled.Coeff) (G : Loss D) (T E ε x z₀ : ℝ)
    (ht : 0 < T) (hE : 0 ≤ E) (he : 0 < ε) (hx : |x| = Real.sqrt ε * Real.exp (-E))
    (hs : ε*budget T (1+2*E) ≤ 1/65536) (hw : Real.sqrt (ε*(1+E)) ≤ T) :
    let z := orbit G ε ⟨x,0,z₀⟩
    let R := Real.sqrt (ε*budget T (1+2*E))
    (∀ k : ℕ, (k:ℝ)*ε ≤ T →
      |(z k).z-(z₀+k*ε)| ≤ 2*R^2*(T+R) ∧
      |(z k).y| + |(z k).z-(z₀+k*ε)| ≤ (3+2*T)*R) ∧
    ∃ k : ℕ, (k:ℝ)*ε ≤ T ∧ Real.sqrt (ε*(1+E))/1024 ≤ (z k).y := by
  obtain ⟨hn,_,hi⟩ := ClassA.seed_data he hE hx
  have eqn := (global_transfer D G T (1+2*E) ε ⟨x,0,z₀⟩ ht.le (by linarith) he hn hi hs).1
  obtain ⟨upper,k,hk,low⟩ := Coupled.coupled_seed D T E ε x z₀ ht hE he hx hs hw
  constructor
  · intro j hj
    simpa only [eqn j hj] using (show _ from upper j hj)
  · exact ⟨k,hk,by rw [eqn k hk]; exact low⟩

#print axioms global_transfer
#print axioms extend
end EoS.Realization

module
public import EoS.R5ConeStatement
public import EoS.R5FermiConeTangent
public import EoS.R5FermiConeNormal
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! R5-04. Verify the repaired predicate for the complete conjugated Euclidean
step on the rotating-normal example, on every cone and near every base. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiGauge.Model
open Flat (Vec Pt)
open Flat.Witness (vec2)

private abbrev st : Vec 2 := EuclideanSpace.single 1 1
private abbrev proj (i : Fin 2) : Vec 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
private theorem perp_coord (y z : Vec 2) :
    Flat.perp data y z = (z 1) • st := by
  change z - inner ℝ axis z • axis = _
  rw [show inner ℝ axis z = z 0 by simp [axis,EuclideanSpace.inner_single_left]]
  ext i
  fin_cases i <;> simp [st,axis,EuclideanSpace.single]

private theorem tangent_vector (ε : ℝ) (p : Pt 2 1) :
    (remainder ε p).1 = (connection (p.1 0) (p.2 0) (p.2 1)) • st := by
  ext i
  fin_cases i
  · have eu (u y x w : ℝ) : deriv (fun v => ambient ε v y (toX y x w) (toW y x w)) u =
        (1+2*u)*x^2/2 - ε/2 := by
      simp_rw [pullback_identity]
      unfold pull FermiGauge.sharp
      simp (disch := fun_prop) [deriv_fun_add,deriv_fun_mul,deriv_fun_sub]
      ring
    have flat0 : (Flat.gd data ε p).1 0 =
        p.1 0 - ((1+2*p.1 0)*(p.2 0)^2/2 - ε/2) := by
      change p.1 0 - fderiv ℝ (fun v : Vec 2 => sharp v*(p.2 0)^2/2 + (p.2 1)^2/2 + ε*(-v 0/2-v 1)) p.1
        (EuclideanSpace.single 0 1) = _
      have d0 := (proj 0).hasFDerivAt (x:=p.1)
      have d1 := (proj 1).hasFDerivAt (x:=p.1)
      have dg := (((d0.const_add 2).add (d0.pow 2)).mul_const ((p.2 0)^2/2)).add_const ((p.2 1)^2/2)
      have dh := ((d0.neg.mul_const (1/2)).sub d1).const_mul ε
      have lin := (dg.add dh).fderiv
      have eq : (fun v : Vec 2 => sharp v*(p.2 0)^2/2+(p.2 1)^2/2 + ε*(-v 0/2-v 1)) =
          fun v => ((2 + v 0 + (v 0)^2)*((p.2 0)^2/2) + (p.2 1)^2/2) +
              ε*((-v 0)*(1/2)-v 1) := by funext v; unfold sharp; ring
      rw [eq]
      change fderiv ℝ (fun v : Vec 2 => ((2 + v 0 + (v 0)^2)*((p.2 0)^2/2) + (p.2 1)^2/2) +
          ε*((-v 0)*(1/2)-v 1)) p.1 = _ at lin
      rw [lin]
      norm_num [proj,EuclideanSpace.single,PiLp.single_apply]
      ring
    change (p.1 0 - deriv (fun u => ambient ε u (p.1 1)
      (toX (p.1 1) (p.2 0) (p.2 1)) (toW (p.1 1) (p.2 0) (p.2 1))) (p.1 0)) -
      (Flat.gd data ε p).1 0 = _
    rw [eu,flat0,sub_self]
    simp [st,EuclideanSpace.single]
  · change (remainder ε p).1 1 = _
    rw [connection_eq]
    simp [st,EuclideanSpace.single]

theorem actual_split_admissible : Cone.SplitAdmissible data remainder := by
  intro K hK y₀ _
  let S := |1-sharp y₀|+1
  let H := |1+2*y₀ 0|+1
  let V := {y : Vec 2 | |1-sharp y| < S} ∩ {y : Vec 2 | |1+2*y 0| < H}
  have vo : IsOpen V := by
    apply IsOpen.inter <;> apply isOpen_lt _ continuous_const <;> first | fun_prop | (unfold sharp; fun_prop)
  have vm : y₀∈V := by
    change |1-sharp y₀| < |1-sharp y₀|+1 ∧ |1+2*y₀ 0| < |1+2*y₀ 0|+1
    constructor <;> linarith
  have s0 : 0 ≤ S := by dsimp [S]; positivity
  have H0 : 0 ≤ H := by dsimp [H]; positivity
  let C := 1+S*K+S+H*K+S*(1+S*K)^2+S*(1+S*K)
  have hc : 0<C := by dsimp [C]; positivity
  have cs : S*K ≤ C ∧ S≤C ∧ H*K ≤ C ∧ S*(1+S*K)^2 ≤ C ∧ S*(1+S*K) ≤ C := by
    dsimp [C]
    have := mul_nonneg s0 (sq_nonneg (1+S*K))
    have := mul_nonneg s0 (show 0≤1+S*K by positivity)
    have := mul_nonneg H0 hK
    have := mul_nonneg s0 hK
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  refine ⟨V,vo,vm,Set.subset_univ _,1/2,C,by norm_num,hc,?_⟩
  intro y hy ξ ε cone
  let x := ξ 0
  let w := ξ 1
  let weight := ε+x^2
  let δ := Real.sqrt weight
  let a := 1-sharp y
  have scale_eq : Cone.scale data ε y ξ = weight := by
    simp [Cone.scale,data,axis,EuclideanSpace.inner_single_left,weight,x]
  have hw : |w| ≤ K*weight := by
    simpa [perp_coord,st,EuclideanSpace.single,PiLp.norm_single,norm_smul,scale_eq,w] using cone.2.2.2
  have hs : |a| ≤ S := hy.1.le
  have hh : |1+2*y 0| ≤ H := hy.2.le
  have he := cone.2.1
  have hl : 0≤weight := by dsimp [weight]; positivity
  have hδ : 0≤δ := Real.sqrt_nonneg _
  have hx : |x| ≤ δ := by
    have hh := Real.sq_sqrt hl
    dsimp [weight,δ] at *
    nlinarith [sq_abs x,abs_nonneg x]
  have ux : |x| ≤ 1/2 := by
    exact (show |x| ≤ ‖ξ‖ by simpa [x] using PiLp.norm_apply_le ξ 0).trans cone.1
  have hsmall : weight ≤ 1 := by
    have hh := abs_le.mp ux
    dsimp [weight]
    nlinarith [cone.2.2.1,mul_nonneg (show 0≤1/2-x by linarith) (show 0≤1/2+x by linarith)]
  have normst : ‖st‖ = 1 := by simp [st,EuclideanSpace.single,PiLp.norm_single]
  have estimate (b : ℝ) (h : |b| ≤ H) : |b*x*w| ≤ C*weight*δ := by
    calc |b*x*w| = |b| * |x| * |w| := by rw [abs_mul,abs_mul]
         _ ≤ (H*δ)*(K*weight) := mul_le_mul (mul_le_mul h hx (abs_nonneg _) H0) hw (abs_nonneg _) (mul_nonneg H0 hδ)
         _ = (H*K)*weight*δ := by ring
         _ ≤ _ := by gcongr; exact cs.2.2.1
  obtain ⟨critical,stable⟩ := normal_cone_bounds (p:=(y,ξ)) he s0 hs hw hsmall
  have qsize : |a*x*w| ≤ C*weight*δ := by
    calc |a*x*w| = |a| * |x| * |w| := by rw [abs_mul,abs_mul]
         _ ≤ (S*δ)*(K*weight) := mul_le_mul (mul_le_mul hs hx (abs_nonneg _) s0) hw (abs_nonneg _) (mul_nonneg s0 hδ)
         _ = (S*K)*weight*δ := by ring
         _ ≤ _ := by gcongr; exact cs.1
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [tangent_vector,norm_smul,normst,mul_one,scale_eq]
    exact qsize
  · have coords : (Cone.flip data y ξ) 0 = -x ∧ (Cone.flip data y ξ) 1 = w := by
      change ((Flat.perp data y ξ - inner ℝ axis ξ • axis) 0 = _) ∧
        ((Flat.perp data y ξ - inner ℝ axis ξ • axis) 1 = _)
      rw [perp_coord,show inner ℝ axis ξ = ξ 0 by simp [axis,EuclideanSpace.inner_single_left]]
      simp [axis,st,EuclideanSpace.single,x,w]
    rw [tangent_vector,tangent_vector,← add_smul,coords.1,coords.2]
    have eq : connection (y 0) (ξ 0) (ξ 1) + connection (y 0) (-x) w = 0 := by unfold connection; dsimp [x,w]; ring
    rw [eq,zero_smul,norm_zero]
    positivity
  · let L := ((a • (x • proj 1 + w • proj 0))).smulRight st
    have hL : HasFDerivAt (fun z => (remainder ε (y,z)).1) L ξ := by
      simp_rw [tangent_vector]
      convert ((((proj 0).hasFDerivAt.mul (proj 1).hasFDerivAt).const_mul a).smul_const st) using 1
      funext z
      dsimp [connection,a,sharp,FermiGauge.sharp,proj]
      rw [mul_assoc]
      rfl
    refine ⟨L,hL.hasFDerivWithinAt,?_,?_⟩
    · change ‖L axis‖ ≤ _
      have val : L axis = (a*w) • st := by
        simp [L,axis,proj,EuclideanSpace.single]
      rw [val,norm_smul,normst,mul_one,Real.norm_eq_abs,abs_mul,scale_eq]
      exact (mul_le_mul hs hw (abs_nonneg _) s0).trans ((by rw [←mul_assoc]; gcongr; exact cs.1) : S*(K*weight) ≤ _)
    · intro z hz
      have z0 : z 0 = 0 := by simpa [data,axis,EuclideanSpace.inner_single_left] using hz
      have val : L z = (a*x*z 1) • st := by simp [L,proj,z0,mul_assoc]
      have zb : |z 1| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z 1
      rw [val,norm_smul,normst,mul_one,Real.norm_eq_abs,abs_mul,abs_mul,scale_eq]
      apply mul_le_mul _ zb (abs_nonneg _) (mul_nonneg hc.le hδ)
      exact (mul_le_mul hs hx (abs_nonneg _) s0).trans (mul_le_mul_of_nonneg_right cs.2.1 hδ)
  · let b := -(1+2*y 0)*x*w
    let L := (b • proj 0).smulRight st
    have hscalar : HasDerivAt (fun u => connection u x w) b (y 0) := by
      have h : DifferentiableAt ℝ (fun u => connection u x w) (y 0) := by
        unfold connection FermiGauge.sharp; fun_prop
      convert h.hasDerivAt using 1
      simp (disch := fun_prop) [connection,FermiGauge.sharp,b,deriv_fun_add,deriv_fun_mul,deriv_fun_sub]
    have hL : HasFDerivAt (fun z => (remainder ε (z,ξ)).1) L y := by
      simp_rw [tangent_vector]
      exact (hscalar.comp_hasFDerivAt y (proj 0).hasFDerivAt).smul_const st
    refine ⟨L,hL.hasFDerivWithinAt,?_⟩
    rw [scale_eq]
    apply L.opNorm_le_bound (by positivity)
    intro z
    have zb : |z 0| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z 0
    have val : L z = (b*z 0) • st := rfl
    rw [val,norm_smul,normst,mul_one,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (estimate (-(1+2*y 0)) (by rw [abs_neg]; exact hh)) zb (abs_nonneg _) (by positivity)
  · rw [scale_eq]
    change |inner ℝ axis _| ≤ _
    rw [show inner ℝ axis (remainder ε (y,ξ)).2 = (remainder ε (y,ξ)).2 0 by simp [axis,EuclideanSpace.inner_single_left]]
    exact critical.trans (mul_le_mul_of_nonneg_right cs.2.2.2.1 (sq_nonneg _))
  · rw [perp_coord,norm_smul,normst,mul_one,scale_eq]
    exact stable.trans (by gcongr; exact cs.2.2.2.2)

#print axioms actual_split_admissible
end EoS.R5.FermiGauge.Model

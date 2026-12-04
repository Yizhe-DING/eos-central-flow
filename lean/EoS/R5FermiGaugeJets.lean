module
public import EoS.R5FermiGaugeFlat
public import EoS.R5FlatVectorCenter
public import EoS.R5FlatSharpStep
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! R5-04. Target: transport the physical quartic and squared cubic drift
coefficients through the local orthogonal gauge. Progress: check the stable
Hessian inverse and the even fourth derivative. Next: use the equality of
the frozen drift integrands on every gauge overlap. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore.Gauge
open Flat (Vec Pt)
open Filter Set
open scoped ContDiff Topology InnerProductSpace
variable {m q : ℕ} {D : Flat.Data m q}

theorem perp_eq (G : Gauge D) {y : Vec m} (hy : y ∈ G.U) (w : Vec (q+1)) :
    G.O y (Flat.perp G.flat y w) = Flat.perp D y (G.O y w) := by
  change G.O y (w - inner ℝ (axis q) w • axis q) = _
  rcases G.top y hy with h|h <;> simp [Flat.perp,h,map_sub,map_smul,(G.O y).inner_map_map]

private theorem hess_neg_dir {f : Vec (q+1) → ℝ} (hf : ContDiff ℝ ∞ f) (z v : Vec (q+1)) :
    Flat.hess f z (-v) (-v) = Flat.hess f z v v := by
  change Flat.SharpStep.dir (Flat.SharpStep.dir f (-v)) (-v) z =
    Flat.SharpStep.dir (Flat.SharpStep.dir f v) v z
  rw [Flat.SharpStep.second_dir hf,Flat.SharpStep.second_dir hf]
  simp

theorem cubic_eq (G : Gauge D) {y : Vec m} (hy : y ∈ G.U) :
    G.O y (Flat.cubicVector G.flat y) = Flat.cubicVector D y := by
  let f (z : Vec (q+1)) := D.g (y,z)
  have sm : ContDiff ℝ ∞ f := D.smoothG.comp (contDiff_const.prodMk contDiff_id)
  have fibre : (fun x => G.flat.g (y,x)) = fun x => f (G.O y x) := by
    funext x
    simp [flat,coords,G.agree hy,f]
  unfold Flat.cubicVector
  rw [fibre]
  change G.O y (Flat.grad (fun z => Flat.hess (fun x => f (G.O y x)) z (axis q) (axis q)) 0) = _
  rw [cubic_isometry (G.O y) sm]
  change _ = Flat.grad (fun z => Flat.hess f z (D.v y) (D.v y)) 0
  rcases G.top y hy with hp|hn
  · rw [hp]
  · simp only [hn,hess_neg_dir sm]

theorem phi_sq_eq (G : Gauge D) {y : Vec m} (hy : y ∈ G.U) :
    (Flat.phi G.flat y)^2 = (Flat.phi D y)^2 := by
  unfold Flat.phi
  rw [← G.cubic_eq hy]
  change _ = (inner ℝ _ (D.v y)/6)^2
  rcases G.top y hy with h|h <;>
    simp [h,(G.O y).inner_map_map,flat,neg_div]

theorem block_inverse (G : Gauge D) {y : Vec m} (hy : y ∈ G.U) (w : Vec (q+1)) :
    G.O y (Function.invFun (Flat.normalBlock G.flat.g y) w) =
      Function.invFun (Flat.normalBlock D.g y) (G.O y w) := by
  have inv₁ := Flat.VectorCenter.normal_invertible G.flat y hy
  have inv₂ := Flat.VectorCenter.normal_invertible D y (G.sub hy)
  have h₁ : Flat.normalBlock G.flat.g y = Flat.Spectrum.hessian G.flat y :=
    funext fun _ => (Flat.Spectrum.hessian_eq ..).symm
  have h₂ : Flat.normalBlock D.g y = Flat.Spectrum.hessian D y :=
    funext fun _ => (Flat.Spectrum.hessian_eq ..).symm
  apply inv₂.injective
  rw [← h₂,Function.rightInverse_invFun (f:=Flat.normalBlock D.g y) (h₂.symm ▸ inv₂.surjective) (G.O y w)]
  rw [← G.block hy]
  change G.O y (Flat.normalBlock G.flat.g y (Function.invFun (Flat.normalBlock G.flat.g y) w)) = G.O y w
  rw [Function.rightInverse_invFun (f:=Flat.normalBlock G.flat.g y) (h₁.symm ▸ inv₁.surjective) w]

private theorem quartic_eq (G : Gauge D) {y : Vec m} (hy : y ∈ G.U) :
    (deriv^[4] (fun t : ℝ => G.flat.g (y,t • G.flat.v y))) 0 =
      (deriv^[4] (fun t : ℝ => D.g (y,t • D.v y))) 0 := by
  let f (t : ℝ) := D.g (y,t • G.O y (axis q))
  have L : (fun t : ℝ => G.flat.g (y,t • G.flat.v y)) = f := by
    funext t
    simp [f,flat,coords,G.agree hy]
  rw [L]
  rcases G.top y hy with hp|hn
  · rw [hp]
  · have R : (fun t : ℝ => D.g (y,t • D.v y)) = fun t => f (-t) := by
      funext t
      simp [hn,f]
    rw [R,← iteratedDeriv_eq_iterate,← iteratedDeriv_eq_iterate,iteratedDeriv_comp_neg]
    norm_num

theorem psi_eq (G : Gauge D) {y : Vec m} (hy : y ∈ G.U) :
    Flat.psiEff G.flat y = Flat.psiEff D y := by
  let a := (1/2:ℝ) • Flat.perp G.flat y (Flat.cubicVector G.flat y)
  have pushed : G.O y a = (1/2:ℝ) • Flat.perp D y (Flat.cubicVector D y) := by
    unfold a
    rw [map_smul,G.perp_eq hy,G.cubic_eq hy]
  unfold Flat.psiEff
  dsimp only
  rw [quartic_eq G hy,← pushed,← G.block_inverse hy,(G.O y).inner_map_map]

#print axioms cubic_eq
#print axioms phi_sq_eq
#print axioms block_inverse
#print axioms psi_eq
end EoS.R5.FermiCore.Gauge

module
public import EoS.R5ConeScalePair
public import EoS.R5ConeFrozenTangentPair
public import EoS.R5ConeCapContinuation
public import EoS.R5ConeRawPerturbation

/-! Read all slowly varying coordinates at both ends of a true pair.
The two scale coordinates retain their cubic Taylor error. The remaining
jets and normal derivative of confinement vary uniformly on the quadratic scale. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric.Fields
open Cone Cone.Critical Cone.Confinement ConeAction.Pair Coordinates
open Flat (Vec Pt)
open Set
variable {m q : ℕ}

theorem slow_pair_prefix (D : Cone.Data m q) (adm : SplitAdmissible D.flat D.remainder)
    {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ regular D) {A B : ℝ} (hA : 1≤A) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ δ (p : Pt m q) k, 0<δ → δ≤μ →
      ‖Flat.perp D.flat p.1 p.2‖≤B*δ^2 →
      let z (j : ℕ) := (step D (δ^2))^[j] p
      (∀ j≤k+2, PhaseBox D K A δ (z j)) → phaseValue D.flat δ (z k)≠0 →
      let y (j : ℕ) := (z j).1
      let s (j : ℕ) := raw D (y j) (Real.log (phaseValue D.flat δ (z j))) (phaseSharp D.flat δ (y j))
      let r := rawEndpoint δ (s k) (beta D (y k)) 0
      |s (k+2) .slope-r .slope|≤C*δ^3 ∧ |s (k+2) .confinement-r .confinement|≤C*δ^3 ∧
      (∀ i, i≠.slope → i≠.confinement → i≠.logAmp → i≠.momentum →
        |s (k+2) i-s k i|≤C*δ^2) ∧ |beta D (y (k+2))-beta D (y k)|≤C*δ^2 := by
  have safe : K ⊆ D.flat.openSet := fun _ h => (sub h).1
  have ap : 0≤A := zero_le_one.trans hA
  obtain ⟨J,c,hJ,hc,tan⟩ := frozen_tangent_pair D adm hk safe (B:=B) ap
  obtain ⟨M,hM,xb⟩ := phase_box D.flat hk safe ap
  let H := max J (M^2)
  have jh : J≤H := le_max_left ..
  obtain ⟨V,u,hV,hu,scale⟩ := scale_pair D hk sub H (hJ.le.trans jh)
  obtain ⟨L,sl⟩ := compact_smooth_lip hk (f:=fun y => raw D y 0 0) (fun _ hy => (slow_smooth D (sub hy) 0 0).1)
  obtain ⟨N,bl⟩ := compact_smooth_lip hk (f:=beta D) (fun _ hy => (slow_smooth D (sub hy) 0 0).2)
  let C := V+(L:ℝ)*J+(N:ℝ)*J
  have caps : V≤C ∧ (L:ℝ)*J≤C ∧ (N:ℝ)*J≤C := by
    dsimp [C]; split_ands <;> linarith only [hV,mul_nonneg L.coe_nonneg hJ.le,mul_nonneg N.coe_nonneg hJ.le]
  refine ⟨C,min 1 (min c u),hV.trans_le caps.1,by positivity,?_⟩
  intro δ p k hd ht entry z box nz y s r
  obtain ⟨d1,dt⟩ := le_min_iff.mp ht
  obtain ⟨dc,du⟩ := le_min_iff.mp dt
  let X := phaseValue D.flat δ (z k)
  have here := box k (by omega)
  have there := box (k+2) le_rfl
  obtain ⟨_,move,size⟩ := tan δ p k hd dc entry (fun j hj => by
    have g := box j (by omega)
    exact ⟨g.1,g.2.1,g.2.2.1⟩)
  have xx := (xb δ (z k) hd d1 here.1 here.2.1 here.2.2.1).1
  have qh : |X^2|≤H := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (by simpa [X] using pow_le_pow_left₀ (abs_nonneg _) xx 2 : X^2≤M^2).trans (le_max_right ..)
  obtain ⟨sa,sb⟩ := scale δ (y k) (y (k+2)) (X^2) hd du here.1 qh
    (move.trans (mul_le_mul_of_nonneg_right jh (pow_nonneg hd.le _)))
  let f := b D (y k)-X^2/2
  have eqn : R3.Action.drive (b D (y k)) (Real.log X)=f := by
    unfold R3.Action.drive f; rw [R4.Action.exp_log_sq nz]
  have ha : r .slope=a D (y k)+2*δ^2*(adot D (y k)+a D (y k)*lam D (y k)*f) := by
    change quad (a D (y k)) 0 (2*(adot D (y k)+a D (y k)*lam D (y k)*R3.Action.drive (b D (y k)) (Real.log X))) δ = _
    rw [eqn]; unfold quad; ring
  have hb : r .confinement=b D (y k)+2*δ^2*(bdot D (y k)+a D (y k)*beta D (y k)*f) := by
    change quad (b D (y k)) 0 (2*(bdot D (y k)+a D (y k)*beta D (y k)*R3.Action.drive (b D (y k)) (Real.log X))) δ = _
    rw [eqn]; unfold quad; ring
  rw [ha,hb]; simp only [←sub_sub]
  refine ⟨sa.trans (mul_le_mul_of_nonneg_right caps.1 (pow_nonneg hd.le _)),
    sb.trans (mul_le_mul_of_nonneg_right caps.1 (pow_nonneg hd.le _)),?_,?_⟩
  · intro i h1 h2 h3 h4
    have e := (norm_le_pi_norm (raw D (y (k+2)) 0 0-raw D (y k) 0 0) i).trans (sl.norm_sub_le there.1 here.1)
    have bound := e.trans ((mul_le_mul_of_nonneg_left size L.coe_nonneg).trans
      (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right caps.2.1 (sq_nonneg δ)))
    cases i <;> first | contradiction | exact bound
  · have e := bl.norm_sub_le there.1 here.1
    exact e.trans ((mul_le_mul_of_nonneg_left size N.coe_nonneg).trans
      (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right caps.2.2 (sq_nonneg δ)))

#print axioms slow_pair_prefix
end EoS.R5.ConeMetric.Fields

module
public import EoS.R5ConePrefixDrift
public import EoS.R5ConeActionEntry
public import EoS.R5ConeCovariance

/-! Goal: remove the phase-box stopping condition for finite slow times.
Progress: initialize the action cap and continue at every integer time.
Next: insert the true local pair law. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Confinement
open Flat (Vec Pt)
open Set
variable {m q : ℕ}

abbrev HasLocalPairs (D : Data m q) :=
  ∀ {K : Set (Vec m)}, IsCompact K → K ⊆ regular D → ∀ {A B : ℝ},
    1≤A → 0≤B → LocalActionPair D K A B

/-- Bounded-depth physical entry gives an unstopped estimate simultaneously
for the original position, centered amplitude and physical action. -/
theorem full_time {mode : FiberBound} (D : Data m q) (adm : AdmissibleFor mode D.flat D.remainder)
    (pairs : HasLocalPairs D) {T : ℝ} {Y : ℝ → Vec m} (hT : 0≤T) (flow : Flow D T Y)
    {B M : ℝ} (hB : 0≤B) :
    ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ ε E p, 0<ε → ε≤μ → 0≤E → E≤M →
      Flat.Entry D.flat B ε E (Y 0) p → ∀ k : ℕ, (k:ℝ)*ε≤T →
      let z := (step D ε)^[k] p
      z.1∈D.flat.openSet ∧ ‖z.1-Y (k*ε)‖+‖z.2‖≤C*Real.sqrt ε ∧
        0<Flat.amplitude D.flat ε z ∧ |action D ε z-gain D Y (k*ε)*action D ε p|≤C*Real.sqrt ε := by
  obtain ⟨K,hk,sub,r,U,e,hr,hU,he,tube,seed⟩ := bounded_seed D hT flow (M:=M) hB
  have arc (t : ℝ) (ht : t∈Icc 0 T) : Y t∈K := tube t ht _ (by simpa using hr.le)
  obtain ⟨G,hG,bgain⟩ := gain_bounds D hk sub hT arc
  let Q := G*U+1
  have U0 : 0≤U := by linarith
  have UQ : U≤Q := by dsimp [Q]; nlinarith only [mul_le_mul_of_nonneg_right hG U0]
  obtain ⟨A,u,hA,hu,extend⟩ := continue_from_cap D adm hk sub hr hT flow tube hB Q
  obtain ⟨H,d,hH,hd,drift⟩ := drift_on_prefix D adm hk sub hT flow arc hA hB U0 (pairs hk sub hA hB)
  obtain ⟨X,x,hX,hx,pos⟩ := Position.prefix_position D adm hk sub hT flow arc (by linarith : 0≤A) hB
  let s := min u (min d (min x (1/H)))
  have sp : 0<s := by dsimp [s]; positivity
  let C := X+A+H
  have A0 : 0<A := by linarith
  refine ⟨C,min e (s^2),by dsimp [C]; positivity,by positivity,?_⟩
  intro ε E p ep small E0 eM ent
  let δ := Real.sqrt ε
  have dp : 0<δ := Real.sqrt_pos.mpr ep
  have sq : δ^2=ε := Real.sq_sqrt ep.le
  have ds : δ≤s := Real.sqrt_le_iff.mpr ⟨sp.le,(le_min_iff.mp small).2⟩
  obtain ⟨du,dd,dx,di⟩ := le_min_iff.mp ds |>.imp_right le_min_iff.mp |>.imp_right (And.imp_right le_min_iff.mp)
  have cut := (le_div_iff₀ hH).mp di
  obtain ⟨pK,amp,abs0⟩ := seed ε E p ep (le_min_iff.mp small).1 E0 eM ent
  have hp : ‖p.1-Y 0‖≤B*δ := ent.2.1
  have stable : ‖Flat.perp D.flat p.1 p.2‖≤B*δ^2 := sq.symm ▸ ent.2.2.1
  rw [←sq] at abs0 amp
  obtain ⟨base,next⟩ := extend δ p dp du stable
  have startQ := (le_abs_self _).trans (abs0.trans UQ)
  let z (j : ℕ) := (step D (δ^2))^[j] p
  let t (j : ℕ) := (j:ℝ)*δ^2
  have clock {j k : ℕ} (hj : j≤k) : t j≤t k :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (sq_nonneg _)
  have all (k : ℕ) (kt : t k≤T) :
      (∀ j≤k, PhaseBox D K A δ (z j)) ∧ action D (δ^2) (z k)≤Q := by
    induction k with
    | zero =>
      refine ⟨fun j hj => ?_,startQ⟩
      have j0 : j=0 := by omega
      subst j
      exact base pK amp startQ
    | succ k ih =>
      obtain ⟨prev,cap⟩ := ih ((clock (Nat.le_succ k)).trans kt)
      have good := next k kt hp prev cap
      have path (j : ℕ) (hj : j≤k+1) : PhaseBox D K A δ (z j) := by
        rcases Nat.eq_or_lt_of_le hj with rfl|h
        · exact good
        · exact prev _ (by omega)
      have err := drift δ p (k+1) dp dd kt hp stable abs0 path
      have gb := (bgain _ (show t (k+1) ∈ Icc 0 T from ⟨by dsimp [t]; positivity,kt⟩)).2
      have upper : gain D Y (t (k+1))*action D (δ^2) p ≤ G*U :=
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans abs0) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_right gb U0)
      change |action D (δ^2) (z (k+1))-gain D Y (t (k+1))*action D (δ^2) p|≤H*δ at err
      exact ⟨path,by dsimp only [Q]; linarith only [(abs_le.mp err).2,upper,cut]⟩
  intro k kt
  rw [←sq] at kt ⊢
  obtain ⟨path,_⟩ := all k kt
  have box := path k le_rfl
  have tr := pos δ p k dp dx kt hp stable
    (fun j hj => ⟨(path j hj).1,(path j hj).2.1,(path j hj).2.2.1⟩)
  have ac := drift δ p k dp dd kt hp stable abs0 path
  have positive := (div_pos_iff_of_pos_right dp).mp ((one_div_pos.mpr A0).trans_le box.2.2.2)
  change (z k).1∈D.flat.openSet ∧ ‖(z k).1-Y (t k)‖+‖(z k).2‖≤C*Real.sqrt (δ^2) ∧
    0<Flat.amplitude D.flat (δ^2) (z k) ∧ |action D (δ^2) (z k)-gain D Y (t k)*action D (δ^2) p|≤C*Real.sqrt (δ^2)
  rw [Real.sqrt_sq dp.le]
  refine ⟨(sub box.1).1,?_,positive,ac.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) dp.le)⟩
  change ‖(z k).1-Y (t k)‖≤X*δ at tr
  dsimp only [C]
  linarith only [tr,box.2.1,mul_nonneg hH.le dp.le]

/-- The frozen tracking and drift laws follow from the physical local pair
law. Tracking supplies the long-window covariance on the same cone class. -/
theorem core_of_local_pairs (mode : FiberBound)
    (pairs : ∀ {m q : ℕ} (D : Data m q), AdmissibleFor mode D.flat D.remainder → HasLocalPairs D) :
    CoreFor (fun D => AdmissibleFor mode D.flat D.remainder) := by
  have track : TrackingBoundedStatement (fun D => AdmissibleFor mode D.flat D.remainder) := by
    intro m q hm D adm T Y hT flow B M hB hM
    obtain ⟨C,μ,hC,hμ,law⟩ := full_time D adm (pairs D adm) hT flow (M:=M) hB
    refine ⟨C,μ,hC,hμ,?_⟩
    intro ε E p he small hE em entry k htime
    obtain ⟨mem,bd,_⟩ := law ε E p he small hE em entry k htime
    exact ⟨mem,bd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith only [mul_nonneg he.le hE])) hC.le)⟩
  refine ⟨track,?_,Covariance.of_bounded_tracking mode track⟩
  intro m q hm D adm T Y hT flow B M hB hM
  obtain ⟨C,μ,hC,hμ,law⟩ := full_time D adm (pairs D adm) hT flow (M:=M) hB
  refine ⟨C,μ,hC,hμ,?_⟩
  intro ε E p he small hE em entry k htime
  obtain ⟨_,_,pos,bd⟩ := law ε E p he small hE em entry k htime
  exact ⟨pos,by simpa only [gain,mul_comm (action D ε p)] using bd⟩

#print axioms full_time
#print axioms core_of_local_pairs
end EoS.R5.Cone.Confinement

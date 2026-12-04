module
public import EoS.R5FermiCoreOrbit
public import EoS.R5FermiWindow
public import EoS.R5ConeCovariancePrefix

/-! Transfer position, action, and normal covariance on a compact flow arc
through the supplied Fermi chart to the original Cartesian iterates. -/
@[expose] public section
noncomputable section
namespace EoS.R5.FermiCore
open Flat (Vec Pt)
open Set
open scoped ContDiff
variable {m q d : ℕ}

private theorem compact_lip {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Vec m → Z} {K U : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ U)
    (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) : ∃ L, LipschitzOnWith L f K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  intro x hx
  obtain ⟨L,V,mem,lip⟩ := (((hf x (sub hx)).contDiffAt (hu.mem_nhds (sub hx))).of_le
    (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  exact ⟨L,V,mem_nhdsWithin_of_mem_nhds mem,lip⟩

theorem physical_of_core {mode : Cone.FiberBound} (hm : 1≤m) (D : Data m q d)
    (adm : Cone.AdmissibleFor mode D.flat (remainder D))
    (core : Cone.CoreFor (fun D => Cone.AdmissibleFor mode D.flat D.remainder)) : CoreOn D := by
  intro T Y hT flow B M hB hM
  let Q := asCone D
  obtain ⟨K,A,μ,hK,sub,refK,hA,hμ,_,traj⟩ :=
    Cone.Covariance.controlled_prefix_bounded core.1 hm Q adm hT flow hB hM
  obtain ⟨J,s,hJ,hs,drift⟩ := core.2.1 m q hm Q adm T Y hT flow B M hB hM
  obtain ⟨P,t,hP,ht,cov⟩ := core.2.2 m q hm Q adm T Y hT flow B M hB hM
  obtain ⟨r,hr,domain⟩ := compact_step_domain D hK sub
  obtain ⟨G,lipG⟩ := compact_lip hK sub D.flat.isOpen D.gamma_smooth
  obtain ⟨N,lipN⟩ := compact_lip hK sub D.flat.isOpen D.frame_smooth
  obtain ⟨V,_,_,lipY,_⟩ := Cone.Covariance.flow_bounds Q hT flow
  let posC := ((G:ℝ)+1)*A
  let winC := P+2*A^2*N*(A+V)
  let C := max J (max posC winC)
  have Jle : J≤C := le_max_left ..
  have ple : posC≤C := (le_max_left ..).trans (le_max_right ..)
  have wle : winC≤C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,min (min μ (min s t)) (min (r/2) ((r/(2*A))^2)),hJ.trans_le Jle,by positivity,?_⟩
  intro ε E p he hsmall hE hEM _src entry
  obtain ⟨small,rad⟩ := le_min_iff.mp hsmall
  obtain ⟨μe,st⟩ := le_min_iff.mp small
  have ⟨sε,tε⟩ := le_min_iff.mp st
  let δ := Real.sqrt ε
  have hd : 0<δ := Real.sqrt_pos.mpr he
  have ds : δ^2=ε := Real.sq_sqrt he.le
  have dsmall : δ≤r/(2*A) :=
    (Real.sqrt_le_sqrt (le_min_iff.mp rad).2).trans_eq (Real.sqrt_sq (by positivity))
  have dn : A*δ<r := by nlinarith [(le_div_iff₀ (show 0<2*A by positivity)).mp dsmall]
  have er : |ε|<r := by rw [abs_of_pos he]; linarith [(le_min_iff.mp rad).1]
  let a (j : ℕ) := (Cone.step Q ε)^[j] p
  have facts (j : ℕ) (hj : j*ε≤T) := traj ε E p he μe hE hEM entry j hj
  have safe (j : ℕ) (hj : j*ε≤T) :=
    domain (a j).1 (facts j hj).1 ε (a j).2 er ((facts j hj).2.2.1.trans_lt dn)
  have physical (j : ℕ) (hj : j*ε≤T) : orbit D ε p j = D.chart (a j) :=
    orbit_eq D ε p j (fun i hi => (safe i ((mul_le_mul_of_nonneg_right
      (by exact_mod_cast hi.le : (i:ℝ)≤j) he.le).trans hj)).2)
  constructor
  · intro j hj
    have H := facts j hj
    have inside := (safe j hj).1
    have time : (j:ℝ)*ε ∈ Icc 0 T := ⟨by positivity,hj⟩
    have pos : ‖D.chart (a j) - D.gamma (Y (j*ε))‖ ≤ posC*δ := by
      rw [D.chart_eq _ inside,show ∀ x y z : Vec d, x+y-z=(x-z)+y by intros; abel]
      have g := (lipG.norm_sub_le H.1 (refK _ time)).trans (mul_le_mul_of_nonneg_left H.2.1 G.coe_nonneg)
      exact (norm_add_le ..).trans ((add_le_add g (by simpa using H.2.2.1)).trans_eq (by dsimp [posC,δ]; ring))
    have sqrt : δ ≤ Real.sqrt (ε*(1+E)) := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg he.le hE])
    have law := drift ε E p he sε hE hEM entry j hj
    dsimp only
    rw [physical j hj,D.chart.left_inv inside]
    exact ⟨D.chart.map_source inside,pos.trans (mul_le_mul ple sqrt hd.le (hJ.trans_le Jle).le),
      law.1,law.2.trans (mul_le_mul_of_nonneg_right Jle hd.le)⟩
  · intro k L hL endT u w hu hw
    let y₀ := Y (k*ε)
    let ξ (j : ℕ) := (a (k+j)).2
    let F (j : ℕ) := D.frame (a (k+j)).1
    have times (j : ℕ) (hj : j ≤ L) : ((k+j:ℕ):ℝ)*ε ∈ Icc 0 T :=
      ⟨by positivity,(mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.add_le_add_left hj k : ((k+j:ℕ):ℝ)≤(k+L:ℕ)) he.le).trans endT⟩
    have start : (k:ℝ)*ε ∈ Icc 0 T := by simpa using times 0 (Nat.zero_le _)
    have hvar (j : ℕ) (hj : j<L) :
        ‖(F j).toContinuousLinearMap-(D.frame y₀).toContinuousLinearMap‖ ≤
          N*(A*δ+V*(L*ε)) := by
      have H := facts (k+j) (times j hj.le).2
      have dt : (((k+j:ℕ):ℝ)*ε-k*ε)=(j:ℝ)*ε := by push_cast; ring
      have diff := lipY.norm_sub_le (times j hj.le) start
      rw [Real.norm_eq_abs,dt,abs_of_nonneg (by positivity)] at diff
      apply (lipN.norm_sub_le H.1 (refK _ start)).trans
      apply mul_le_mul_of_nonneg_left _ N.coe_nonneg
      exact (norm_sub_le_norm_sub_add_norm_sub _ (Y ((k+j:ℕ)*ε)) _).trans
        (add_le_add H.2.1 (diff.trans (by gcongr)))
    let R := P*(δ+1/(L*δ)+L*ε)
    have laws (c b : Vec (q+1)) (hc : ‖c‖≤1) (hb : ‖b‖≤1) :=
      cov ε E p he tε hE hEM entry k L hL endT c b hc hb
    have normal (j : ℕ) (hj : j<L) : ‖ξ j‖≤A*δ := (facts (k+j) (times j hj.le).2).2.2.1
    have cmp := moving_window hL (D.frame y₀) F ξ hd (A:=A) (η:=(N:ℝ)*(A*δ+V*(L*ε)))
      (by positivity) (σ:=Cone.sigma2 Q y₀) (R:=R) (D.flat.v y₀) normal hvar
      (fun c b hc hb => by rw [ds]; simpa only [R,ξ,a,y₀,Q,asCone,δ] using laws c b hc hb) u w hu hw
    have disp (j : ℕ) (hj : j<L) : displacement D (orbit D ε p (k+j)) = F j (ξ j) := by
      rw [physical _ (times j hj.le).2,displacement_eq D (safe _ (times j hj.le).2).1]
    dsimp only
    rw [Finset.sum_congr rfl (fun j hj => by rw [disp j (Finset.mem_range.mp hj)])]
    rw [ds] at cmp
    apply cmp.trans
    let b := δ+1/(L*δ)+L*ε
    have le₁ : δ≤b := by dsimp [b]; linarith [show 0 ≤ 1/((L:ℝ)*δ) by positivity,show 0 ≤ (L:ℝ)*ε by positivity]
    have le₂ : L*ε≤b := by dsimp [b]; linarith [show 0 ≤ 1/((L:ℝ)*δ) by positivity,show 0 ≤ (L:ℝ)*ε by positivity]
    have posb : 0≤b := hd.le.trans le₁
    have major : A*δ+V*(L*ε) ≤ (A+V)*b := by
      rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left le₁ hA.le)
        (mul_le_mul_of_nonneg_left le₂ V.coe_nonneg)
    calc R+2*A^2*((N:ℝ)*(A*δ+V*(L*ε))) ≤ R+2*A^2*((N:ℝ)*((A+V)*b)) := by gcongr
         _ = winC*b := by dsimp [R,winC,b]; ring
         _ ≤ C*b := mul_le_mul_of_nonneg_right wle posb

#print axioms physical_of_core
end EoS.R5.FermiCore

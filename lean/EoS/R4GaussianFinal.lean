module

public import EoS.R4GaussianScore
public import EoS.R4GaussianJet
public import EoS.R4GaussianMeasurable
public import EoS.R4GaussianRate
public import EoS.R4GaussianSliding
public import EoS.R4GaussianWitness

@[expose] public section
noncomputable section
namespace EoS.R4.Gauss
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

private theorem square_norm (p : Plane) : Gaussian.square p≤2*‖p‖^2 := by
  have a : |p.1|≤‖p‖ := le_max_left _ _
  have b : |p.2|≤‖p‖ := le_max_right _ _
  have az := pow_le_pow_left₀ (abs_nonneg _) a 2
  have bz := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at az bz
  dsimp [Gaussian.square]; linarith

private theorem general_of_score (sqLaw : ScoreTransition) : GaussianWeakLaw := by
  classical
  intro D T Y hT sol M η hM hη
  obtain ⟨L,ρ,a,hL,hρ,ha,J,jet⟩ := compact_gaussian_jet D T Y hT sol M hM
  have lp : 0<L := zero_lt_one.trans_le hL
  let θ := min η ρ
  have θp : 0<θ := lt_min hη hρ
  let r := min 1 (θ/2)
  have rp : 0<r := lt_min zero_lt_one (by positivity)
  have r1 : r≤1 := min_le_left _ _
  obtain ⟨H,hH,sq⟩ := sqLaw L r a hL rp r1 ha
  have hh : 0<H := zero_lt_one.trans_le hH
  let K := 2*L^2/r^2
  have kn : 0≤K := by dsimp [K]; positivity
  obtain ⟨C,hC,rate⟩ := gauss_rate T H K hT hH kn
  let m := min (1/L) (θ/(2*L))
  have mp : 0<m := lt_min (by positivity) (by positivity)
  refine ⟨C,m^2,hC,sq_pos_of_pos mp,?_⟩
  intro ε ν E x he he' _ _ hE hEM hx k tk
  let δ := Real.sqrt ε
  let τ := ν/δ
  let p₀ : Point := ⟨x,0,Y 0⟩
  have dp : 0<δ := Real.sqrt_pos.mpr he
  have d2 : δ^2=ε := Real.sq_sqrt he.le
  have dt : δ*τ=ν := by dsimp [τ]; field_simp
  have dm : δ≤m := Real.sqrt_le_iff.mpr ⟨mp.le,he'⟩
  have dl : δ≤1/L := dm.trans (min_le_left _ _)
  have d1 : δ≤1 := by have H := (le_div_iff₀ lp).mp dl; nlinarith only [H,mul_le_mul_of_nonneg_right hL dp.le]
  have small : L*δ+r≤θ := by
    have H := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) lp)).mp (dm.trans (min_le_right _ _))
    have R : r≤θ/2 := min_le_right _ _
    linarith only [H,R]
  have start : obs D (δ^2) p₀=refPath D Y E 0 := by
    change (_,physical D (δ^2) ⟨x,0,Y 0⟩)=_
    simp [refPath,p₀,d2,initial_area he hx,factor]
  have nz : p₀.x≠0 := abs_pos.mp (hx ▸ mul_pos dp (Real.exp_pos _))
  have dv : deviation D (δ^2) Y E 0 p₀=0 := by
    simp [deviation,start,p₀]
  have ok₀ : ¬bad D δ Y E θ 0 p₀ := by simpa [bad,dv] using And.intro nz θp
  have mono : jointExit D ε ν Y E x η k⊆ shiftedExit D δ ν Y E θ 0 k p₀ := by
    intro w hw
    obtain ⟨j,hj,b⟩ := hw
    refine ⟨j,hj,?_⟩
    simp only [Nat.zero_add,d2]
    exact b.imp_right ((min_le_left η ρ).trans)
  have base := measure_mono (μ:=law k) mono
  apply base.trans
  change risk D δ ν Y E θ 0 k p₀ ≤ _
  by_cases hk : k=0
  · subst k; rw [risk_zero_good ok₀]; exact bot_le
  have posk : 1≤k := by omega
  let S := score D Y J δ E θ r
  let b := H*(δ^3+τ^2)
  let A := 1+H*δ^2
  have bn : 0≤b := by dsimp [b]; positivity
  have a1 : 1≤A := by dsimp [A]; linarith only [mul_nonneg hh.le (sq_nonneg δ)]
  have out (i p) (h : bad D δ Y E θ i p) : S i p=1 := by simp [S,score,h]
  have get (i : ℕ) (hi : i<k) (p : Point) (good : ¬bad D δ Y E θ i p) :
      JetAt D Y J δ E L a i p := by
    have b := not_or.mp good
    have lim : ((i:ℝ)*δ^2)+δ^2≤T := by
      have n := mul_le_mul_of_nonneg_right (show (↑(i+1):ℝ)≤k by exact_mod_cast hi) he.le
      rw [Nat.cast_succ,add_mul,one_mul] at n
      simpa only [d2] using n.trans tk
    exact jet δ E ((i:ℝ)*δ^2) dp dl hE hEM (by positivity) lim p b.1
      ((le_of_not_ge b.2).trans (min_le_right _ _))
  have one (i : ℕ) (hi : i<k) (p : Point) (sat : S i p<1) :
      let f (g : ℝ) := S (i+1) (kick (gd D (δ^2) p) (ν*g))
      (∫⁻ g, (ENNReal.ofReal (f g)+ENNReal.ofReal (f (-g)))/2 ∂gaussianReal 0 1) ≤
        ENNReal.ofReal (A*S i p+b) := by
    have g : ¬bad D δ Y E θ i p := fun h => sat.ne (out _ _ h)
    simpa only [dt] using sq D Y J δ τ E θ i p dp d1 small (get i hi p g) sat
  have iter := risk_iteration (ν:=ν) (Y:=Y) (δ:=δ) (η:=θ) a1 bn S (score_bounds δ E θ r) out
    (fun i n p => measurable_shiftedExit D δ ν Y E θ i n p dp) one k 0 (by omega) p₀
  apply iter.trans (ENNReal.ofReal_le_ofReal _)
  have g₀ := (get 0 (by omega) p₀ ok₀).1
  change ‖obs D (δ^2) p₀-(p₀.z,J δ p₀)‖+|p₀.r|≤L*δ at g₀
  have errcap : ‖err D Y J δ E 0 p₀‖≤L*δ := by
    simp only [err,Nat.cast_zero,zero_mul,←start]
    rw [norm_sub_rev]
    linarith only [g₀,abs_nonneg p₀.r]
  have sqcap := (square_norm (err D Y J δ E 0 p₀)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) errcap 2) (by norm_num : (0:ℝ)≤2))
  have sc : S 0 p₀ ≤ K*δ^2 := by
    simp only [S,score,ok₀,↓reduceIte]
    apply (min_le_right _ _).trans
    calc
      _ ≤ 2*(L*δ)^2/r^2 := div_le_div_of_nonneg_right sqcap (sq_nonneg r)
      _ = _ := by dsimp [K]; ring
  have rr := rate δ τ dp d1 k (by rwa [d2])
  have ratio : τ/δ=ν/ε := by dsimp only [τ]; rw [←d2]; field_simp
  rw [ratio] at rr
  exact (mul_le_mul_of_nonneg_left (add_le_add_left sc _) (pow_nonneg (zero_le_one.trans a1) k)).trans rr

theorem gaussian_weak_law : GaussianWeakLaw := general_of_score score_transition
theorem sliding_weak_law : SlidingNoiseLaw := sliding_of_gaussian gaussian_weak_law
theorem sliding_witness : GaussianSlidingWitness := sliding_witness_of_law sliding_weak_law

example : type_of% gaussian_weak_law = GaussianWeakLaw := rfl
example : type_of% sliding_weak_law = SlidingNoiseLaw := rfl
example : type_of% sliding_witness = GaussianSlidingWitness := rfl
#print axioms gaussian_weak_law
#print axioms sliding_weak_law
#print axioms sliding_witness
end EoS.R4.Gauss

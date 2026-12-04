module

public import EoS.R5RobustStatement
public import EoS.R5FlatDivision
public import EoS.R5FlatProjector

/- Target: divide the admissible coefficient by the squared signed amplitude,
   retaining dependence on the rescaled normal direction and the base point.
   The signed coordinate turns successive flips into nearby parameter values. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Robust.Parity
open Flat (Vec Pt)
open Flat.Division Filter Set
open scoped ContDiff Topology
variable {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- Quadratic vanishing on a neighborhood permits two *jointly smooth*
Hadamard divisions, including on the parameterized zero slice. -/
theorem signed_division {f : ℝ × P → Z} {c : P} (hf : ContDiffAt ℝ ∞ f (0,c))
    {K : ℝ} (hb : ∀ᶠ p in 𝓝 ((0:ℝ),c), ‖f p‖ ≤ K*p.1^2) :
    ∃ Q : ℝ × P → Z, ContDiffAt ℝ ∞ Q (0,c) ∧
      ∀ᶠ p in 𝓝 ((0:ℝ),c), f p = p.1^2 • Q p := by
  let g := quotient f
  let Q := quotient g
  have hg : ContDiffAt ℝ ∞ g (0,c) := quotient_smoothAt hf
  refine ⟨Q,quotient_smoothAt hg,?_⟩
  have reg : ∀ᶠ p in 𝓝 ((0:ℝ),c), ContinuousAt g p := by
    filter_upwards [(hg.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with p hp
    exact hp.continuousAt
  have data := (hb.and (factor_eventually hf)).and reg
  rw [nhds_prod_eq] at data
  obtain ⟨U,hU,V,hV,inc⟩ := mem_prod_iff.mp data
  have origin : (0:ℝ) ∈ U := mem_of_mem_nhds hU
  have zero (y : P) (hy : y ∈ V) : f (0,y) = 0 := by
    have h := (inc (a:=(0,y)) ⟨origin,hy⟩).1.1
    exact norm_le_zero_iff.mp (by simpa using h)
  have zero1 (y : P) (hy : y ∈ V) : g (0,y) = 0 := by
    have cc : ContinuousAt (fun t : ℝ => g (t,y)) 0 :=
      (inc (a:=(0,y)) ⟨origin,hy⟩).2.comp (f:=fun t : ℝ => (t,y))
        (continuousAt_id.prodMk continuousAt_const)
    have bd : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖g (t,y)‖ ≤ K*|t| := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hU,self_mem_nhdsWithin] with t ht ht0
      have ne : t ≠ 0 := ht0
      obtain ⟨size,factor⟩ := (inc (a:=(t,y)) ⟨ht,hy⟩).1
      simp only [zero y hy,sub_zero] at factor
      rw [factor,norm_smul,Real.norm_eq_abs] at size
      apply le_of_mul_le_mul_left (a:=|t|) _ (abs_pos.mpr ne)
      calc
        _ ≤ K*t^2 := size
        _ = |t| * (K * |t|) := by rw [← sq_abs t]; ring
    have l := le_of_tendsto_of_tendsto
      ((cc.norm.tendsto).mono_left nhdsWithin_le_nhds)
      (((continuous_const.mul continuous_abs).continuousAt (x:=(0:ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds) bd
    exact norm_le_zero_iff.mp (by simpa using l)
  have hv : ∀ᶠ p in 𝓝 ((0:ℝ),c), p.2 ∈ V := continuous_snd.continuousAt hV
  filter_upwards [hv,factor_eventually hf,factor_eventually hg] with p hp h0 h1
  rw [zero p.2 hp,sub_zero] at h0
  rw [zero1 p.2 hp,sub_zero] at h1
  change f p = p.1 • g p at h0
  rw [h0,h1,smul_smul,pow_two]

abbrev Blowup (m q : ℕ) := ℝ × (Vec m × Vec (q+1))

/-- In the signed blow-up ξ=t u, ε=t² the coefficient of t³ is smooth.
Both signs use the same coefficient. The error need only satisfy the original
order-four bound and may have no regularity. -/
theorem signed_tangent {m q : ℕ} (D : Data m q) (y : Vec m) (hy : y ∈ D.flat.openSet)
    (u : Vec (q+1)) :
    ∃ (H : Blowup m q → Vec m) (C : ℝ), 0 < C ∧ ContDiffAt ℝ ∞ H (0,y,u) ∧
      ∀ᶠ p in 𝓝 ((0:ℝ),y,u), ‖(D.remainder (p.1^2) (p.2.1,p.1 • p.2.2)).1 -
        p.1^3 • H p‖ ≤ C*p.1^4 := by
  obtain ⟨V,op,mem,_,r,C,hr,hC,A,smooth,bounds⟩ := D.admissible y hy
  let c : Blowup m q := (0,y,u)
  let lift (p : Blowup m q) : Pt m q × ℝ := ((p.2.1,p.1 • p.2.2),p.1^2)
  have hl : ContDiff ℝ ∞ lift := by dsimp [lift]; fun_prop
  let U := (V ×ˢ Metric.ball (0 : Vec (q+1)) r) ×ˢ Ioo (-r) r
  have openU : IsOpen U := (op.prod Metric.isOpen_ball).prod isOpen_Ioo
  have atc : lift c ∈ U := by
    change (y,(0:ℝ) • u) ∈ V ×ˢ Metric.ball 0 r ∧ (0:ℝ)^2 ∈ Ioo (-r) r
    exact ⟨⟨mem,by simpa using hr⟩,by simp [hr]⟩
  let f := A ∘ lift
  have sf : ContDiffAt ℝ ∞ f c := (smooth.contDiffAt (openU.mem_nhds atc)).comp c hl.contDiffAt
  let B := ‖u‖+1
  let L := 1+B^2
  have bpos : 0 < B := by dsimp [B]; positivity
  have lpos : 0 < L := by dsimp [L]; positivity
  have nearU : ∀ᶠ p in 𝓝 c, lift p ∈ U := hl.continuous.continuousAt (openU.mem_nhds atc)
  have nearB : ∀ᶠ p in 𝓝 c, ‖p.2.2‖ < B :=
    (continuous_snd.snd.norm.continuousAt (x:=c)).eventually_lt continuousAt_const
      (by change ‖u‖ < ‖u‖+1; linarith)
  have scales : ∀ᶠ p in 𝓝 c,
      (‖f p‖ ≤ (C*L)*p.1^2) ∧
      ‖(D.remainder (p.1^2) (p.2.1,p.1 • p.2.2)).1 -
        f p (Flat.Spectrum.topProjector D.flat p.2.1 (p.1 • p.2.2))‖ ≤ (C*L^2)*p.1^4 := by
    filter_upwards [nearU,nearB] with p hp hb
    obtain ⟨⟨memV,small⟩,_,smallε⟩ := hp
    have hn : ‖p.1 • p.2.2‖ < r := by simpa [lift,Metric.mem_ball] using small
    obtain ⟨size,err,_⟩ := bounds p.2.1 memV (p.1 • p.2.2) hn.le (p.1^2) (sq_nonneg _)
      (show p.1^2 ≤ r from smallε.le)
    have cap : p.1^2+‖p.1 • p.2.2‖^2 ≤ L*p.1^2 := by
      rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      dsimp [L]
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb.le 2)
        (sq_nonneg p.1)]
    constructor
    · exact size.trans (by nlinarith only [mul_le_mul_of_nonneg_left cap hC.le])
    · apply err.trans
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cap 2) hC.le]
  obtain ⟨Q,hQ,eqn⟩ := signed_division sf (scales.mono fun _ h => h.1)
  let H (p : Blowup m q) := Q p (Flat.Spectrum.topProjector D.flat p.2.1 p.2.2)
  have proj := (Flat.Spectrum.topProjector_smooth D.flat).contDiffAt (D.flat.isOpen.mem_nhds hy)
  have hH : ContDiffAt ℝ ∞ H c := hQ.clm_apply
    ((proj.comp (f:=fun p : Blowup m q => p.2.1) c contDiffAt_snd.fst).clm_apply contDiffAt_snd.snd)
  refine ⟨H,C*L^2,by positivity,hH,?_⟩
  filter_upwards [eqn,scales] with p he h
  have h' := h.2
  rw [he,map_smul] at h'
  simpa only [H,smul_apply,map_smul,smul_smul,← pow_succ'] using h'

/-- Opposite signed states in the same chart leave an order-four residual
   whenever their signed coordinates move by at most Bδ. The estimate uses
   the original, potentially nonsmooth tangent errors at both states. -/
theorem paired_tangent {m q : ℕ} (D : Data m q) (y : Vec m) (hy : y ∈ D.flat.openSet)
    (u : Vec (q+1)) (B : ℝ) (hB : 0 ≤ B) :
    ∃ U ∈ 𝓝 ((0:ℝ),y,u), ∃ K : ℝ, 0 < K ∧
      ∀ δ : ℝ, 0 ≤ δ → ∀ y₀ y₁ u₀ u₁,
      (δ,y₀,u₀) ∈ U → (-δ,y₁,u₁) ∈ U →
      ‖((δ,y₀,u₀) : Blowup m q)-(-δ,y₁,u₁)‖ ≤ B*δ →
      ‖(D.remainder (δ^2) (y₀,δ • u₀)).1 +
        (D.remainder (δ^2) (y₁,(-δ) • u₁)).1‖ ≤ K*δ^4 := by
  obtain ⟨H,C,hC,sm,law⟩ := signed_tangent D y hy u
  obtain ⟨L,V,hV,lip⟩ := (sm.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  let R (p : Blowup m q) := (D.remainder (p.1^2) (p.2.1,p.1 • p.2.2)).1
  let U := V ∩ {p : Blowup m q | ‖R p-p.1^3 • H p‖ ≤ C*p.1^4}
  refine ⟨U,inter_mem hV law,2*C+L*B,by positivity,?_⟩
  intro δ hδ y₀ y₁ u₀ u₁ hp hn dist
  let p : Blowup m q := (δ,y₀,u₀)
  let n : Blowup m q := (-δ,y₁,u₁)
  have rp : ‖R p-δ^3 • H p‖ ≤ C*δ^4 := hp.2
  have rn : ‖R n+δ^3 • H n‖ ≤ C*δ^4 := by
    have err : ‖R n-(-δ)^3 • H n‖ ≤ C*(-δ)^4 := hn.2
    rw [show (-δ)^3 = -(δ^3) by ring, show (-δ)^4 = δ^4 by ring,
      neg_smul,sub_neg_eq_add] at err
    exact err
  have dh : ‖H p-H n‖ ≤ L*(B*δ) :=
    (lip.norm_sub_le hp.1 hn.1).trans (mul_le_mul_of_nonneg_left dist L.coe_nonneg)
  have size : ‖R p+R n‖ ≤ (2*C+L*B)*δ^4 := by
    calc
      _ = ‖((R p-δ^3 • H p)+(R n+δ^3 • H n)) + δ^3 • (H p-H n)‖ := by
        congr 1
        rw [smul_sub]; abel
      _ ≤ (‖R p-δ^3 • H p‖+‖R n+δ^3 • H n‖)+‖δ^3 • (H p-H n)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (C*δ^4+C*δ^4)+δ^3*(L*(B*δ)) := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hδ 3)]
        exact add_le_add (add_le_add rp rn) (mul_le_mul_of_nonneg_left dh (pow_nonneg hδ 3))
      _ = _ := by ring
  simpa only [R,p,n,neg_sq] using size

#print axioms signed_division
#print axioms signed_tangent
#print axioms paired_tangent
end EoS.R5.Robust.Parity

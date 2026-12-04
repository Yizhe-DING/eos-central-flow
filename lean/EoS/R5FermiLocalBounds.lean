module
public import EoS.R5FermiFactorDerivatives

/-! Goal: estimate locally factored remainders including zero radius and both
signs. Progress: germ bounds. Next: compact parameter cover. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Fermi.Weighted
open Flat (Vec Pt)
open Filter Set
open scoped ContDiff Topology
variable {m q : ℕ}

def LocalFactors (v : Vec (q+1)) (R : State m q → Pt m q) (a : Param m q) : Prop :=
  ∃ (T : ℝ × Param m q → Vec m) (W : ℝ × Param m q → Vec (q+1))
    (Z : ℝ × Param m q → ℝ),
    ContDiffAt ℝ ∞ T (0,a) ∧ ContDiffAt ℝ ∞ W (0,a) ∧ ContDiffAt ℝ ∞ Z (0,a) ∧
    ∀ᶠ p in 𝓝 ((0:ℝ),a), (R (ray v p)).1 = p.1^3 • T p ∧
      (R (ray v p)).2 = p.1^3 • W p ∧ inner ℝ v (R (ray v p)).2 = p.1^4 * Z p

structure RayBounds (v : Vec (q+1)) (R : State m q → Pt m q) (C : ℝ) (p : ℝ × Param m q) : Prop where
  diff : DifferentiableAt ℝ (fun z => (R z).1) (ray v p)
  tangent : ‖(R (ray v p)).1‖ ≤ C * |p.1|^3
  flip : ‖(R (ray v p)).1 + (R (ray v (-p.1,p.2))).1‖ ≤ C * |p.1|^4
  base : ‖td (fun z => (R z).1) (ray v p)‖ ≤ C * |p.1|^3
  top : ‖nd (fun z => (R z).1) (ray v p) v‖ ≤ C * |p.1|^2
  fiber : ‖nd (fun z => (R z).1) (ray v p)‖ ≤ C * |p.1|
  critical : |inner ℝ v (R (ray v p)).2| ≤ C * |p.1|^4
  normal : ‖(R (ray v p)).2‖ ≤ C * |p.1|^3

theorem RayBounds.mono {v : Vec (q+1)} {R : State m q → Pt m q} {C J : ℝ} {p}
    (h : RayBounds v R C p) (b : C ≤ J) : RayBounds v R J p := by
  refine ⟨h.diff,h.tangent.trans ?_,h.flip.trans ?_,h.base.trans ?_,h.top.trans ?_,
    h.fiber.trans ?_,h.critical.trans ?_,h.normal.trans ?_⟩ <;>
    exact mul_le_mul_of_nonneg_right b (by positivity)

private theorem fill_radius {P : Type*} [TopologicalSpace P] {a : P}
    {G : ℝ × P → ℝ} {C : ℝ} {n : ℕ}
    (reg : ∀ᶠ p in 𝓝 ((0:ℝ),a), ContinuousAt G p)
    (bound : ∀ᶠ p in 𝓝 ((0:ℝ),a), p.1 ≠ 0 → G p ≤ C*|p.1|^n) :
    ∀ᶠ p in 𝓝 ((0:ℝ),a), G p ≤ C*|p.1|^n := by
  filter_upwards [reg,bound.eventually_nhds] with ⟨t,b⟩ hc h
  by_cases ne : t = 0
  · subst t
    have line : ContinuousAt (fun s : ℝ => (s,b)) 0 := continuousAt_id.prodMk continuousAt_const
    have bd : ∀ᶠ s in 𝓝[≠] (0:ℝ), G (s,b) ≤ C*|s|^n := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (line.tendsto h),self_mem_nhdsWithin] with s hs hne
      exact hs hne
    exact le_of_tendsto_of_tendsto ((hc.comp (f:=fun s : ℝ => (s,b)) line).tendsto.mono_left nhdsWithin_le_nhds)
      ((continuous_const.mul (continuous_abs.pow n)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) bd
  · exact h.self_of_nhds ne

private theorem local_bound {E P : Type*} [NormedAddCommGroup E] [TopologicalSpace P]
    {f : P → E} {a : P} (h : ContinuousAt f a) :
    ∀ᶠ p in 𝓝 a, ‖f p‖ ≤ ‖f a‖+1 := h.norm.tendsto.eventually_le_const (by linarith)

theorem local_ray_bounds {v : Vec (q+1)} {R : State m q → Pt m q} {a : Param m q}
    (smooth : ContDiffAt ℝ ∞ R ((a.1,0),0)) (factors : LocalFactors v R a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 ((0:ℝ),a), RayBounds v R C p := by
  obtain ⟨T,W,Z,ht,hw,hz,eq⟩ := factors
  let F (z : State m q) := (R z).1
  let o : ℝ × Param m q := (0,a)
  have ho : ray v o = ((a.1,0),0) := by simp [o,ray]
  have hs : ContDiffAt ℝ ∞ F (ray v o) := ho ▸ smooth.fst
  obtain ⟨L,V,mem,lip⟩ := (ht.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  let C := (‖T o‖+1)+(‖W o‖+1)+(‖Z o‖+1)+(‖fderiv ℝ T o‖+1)+2*(L:ℝ)+1
  have up : ‖T o‖+1≤C ∧ ‖W o‖+1≤C ∧ ‖Z o‖+1≤C ∧ ‖fderiv ℝ T o‖+1≤C ∧ 2*(L:ℝ)≤C := by
    dsimp [C]; split_ands <;> linarith [norm_nonneg (T o),norm_nonneg (W o),abs_nonneg (Z o),norm_nonneg (fderiv ℝ T o),L.coe_nonneg]
  have rev : ContinuousAt (fun p : ℝ × Param m q => (-p.1,p.2)) o :=
    continuousAt_fst.neg.prodMk continuousAt_snd
  have ro : (-o.1,o.2) = o := by simp [o]
  have revt : Tendsto (fun p : ℝ × Param m q => (-p.1,p.2)) (𝓝 o) (𝓝 o) := by
    simpa only [ro] using rev.tendsto
  have sr : ∀ᶠ p in 𝓝 o, ContDiffAt ℝ 1 F (ray v p) := (ray_smooth v).continuous.continuousAt
    ((hs.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp))
  have sT := (ht.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have bD := local_bound (ht.fderiv_right (m:=0) (by simp)).continuousAt
  have db : ∀ᶠ p in 𝓝 o, p.1 ≠ 0 →
      ‖td F (ray v p)‖ ≤ C*|p.1|^3 ∧ ‖nd F (ray v p) v‖ ≤ C*|p.1|^2 ∧
      ‖nd F (ray v p)‖ ≤ C*|p.1|^1 := by
    filter_upwards [sr,sT,eq.eventually_nhds,bD] with p hf ht' e b hn
    obtain ⟨bb,bt,bf⟩ := derivatives_of_factor hn (hf.differentiableAt (by simp))
      (ht'.differentiableAt (by simp)) (e.mono fun _ k => k.1)
    rw [pow_one]
    refine ⟨bb.trans ?_,bt.trans ?_,bf.trans ?_⟩ <;>
      exact mul_le_mul_of_nonneg_right (b.trans up.2.2.2.1) (by positivity)
  have regs : ∀ᶠ p in 𝓝 o, ContinuousAt (fun p => ‖td F (ray v p)‖) p ∧
      ContinuousAt (fun p => ‖nd F (ray v p) v‖) p ∧
      ContinuousAt (fun p => ‖nd F (ray v p)‖) p := by
    filter_upwards [(ray_smooth v).continuous.continuousAt
      ((hs.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).eventually (by simp))] with p hp
    change ContDiffAt ℝ 2 F (ray v p) at hp
    have d := (hp.fderiv_right (by norm_num : (0:WithTop ℕ∞) + 1 ≤ 2)).continuousAt
    have t := (d.clm_comp (continuousAt_const (y:=tangentIn (m:=m) (q:=q)))).comp ((ray_smooth v).continuous.continuousAt (x:=p))
    have w := (d.clm_comp (continuousAt_const (y:=normalIn (m:=m) (q:=q)))).comp
      ((ray_smooth v).continuous.continuousAt (x:=p))
    exact ⟨t.norm,(w.clm_apply continuousAt_const).norm,w.norm⟩
  have db₁ := fill_radius (regs.mono fun _ h => h.1) (db.mono fun _ h hn => (h hn).1)
  have db₂ := fill_radius (regs.mono fun _ h => h.2.1) (db.mono fun _ h hn => (h hn).2.1)
  have db₃ := fill_radius (regs.mono fun _ h => h.2.2) (db.mono fun _ h hn => (h hn).2.2)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [db₁,db₂,db₃,sr,eq,revt eq,mem,revt mem,
    local_bound ht.continuousAt,local_bound hw.continuousAt,local_bound hz.continuousAt]
    with p by' bx bw hf he hr hp hm bT bW bZ
  refine ⟨hf.differentiableAt (by simp),?_,?_,by',bx,by simpa using bw,?_,?_⟩
  · rw [he.1,norm_smul,Real.norm_eq_abs,abs_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (bT.trans up.1) (by positivity)
  · have d := lip.dist_le_mul p hp (-p.1,p.2) hm
    have dist' : dist p (-p.1,p.2) = 2*|p.1| := by
      rw [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0 ≤ dist p.1 (-p.1,p.2).1)]
      change dist p.1 (-p.1) = _
      rw [Real.dist_eq,sub_neg_eq_add,←two_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    rw [dist',dist_eq_norm] at d
    have step : ‖T p - T (-p.1,p.2)‖ ≤ (2*(L:ℝ))*|p.1| := by
      simpa [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_assoc,mul_comm,mul_left_comm] using d
    rw [he.1,hr.1,show (-p.1)^3= -(p.1^3) by ring,neg_smul,←sub_eq_add_neg,←smul_sub,
      norm_smul,Real.norm_eq_abs,abs_pow]
    calc
      _ ≤ |p.1|^3 * ((2*(L:ℝ))*|p.1|) := mul_le_mul_of_nonneg_left step (by positivity)
      _ = (2*(L:ℝ))*|p.1|^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right up.2.2.2.2 (by positivity)
  · rw [he.2.2,abs_mul,abs_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (bZ.trans up.2.2.1) (by positivity)
  · rw [he.2.1,norm_smul,Real.norm_eq_abs,abs_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (bW.trans up.2.1) (by positivity)

#print axioms local_ray_bounds
end EoS.R5.Fermi.Weighted

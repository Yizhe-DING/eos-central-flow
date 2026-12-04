module

public import EoS.R5CycleObstructionStatement

/- Normal jets, global geometry and exclusion of two-cycles for the exact gradient map. -/
public section
noncomputable section
namespace EoS.R5.CycleObstruction

private theorem sharp_lower (y : ℝ) : 7/4 ≤ GlobalSeed.s y := by
  unfold GlobalSeed.s
  nlinarith [sq_nonneg (y+1/2)]

private theorem s_deriv (y : ℝ) : deriv GlobalSeed.s y = 1+2*y := by
  unfold GlobalSeed.s
  simp (disch := fun_prop) [deriv_fun_add]

private theorem x1 (c x y z : ℝ) : dx (g c) (x,y,z) =
    GlobalSeed.s y*x + 4*quartic c z*x^3 + 12*x^5 := by
  unfold dx g
  simp (disch := fun_prop) [deriv_fun_add]
  ring

private theorem x2 (c x y z : ℝ) : dx (dx (g c)) (x,y,z) =
    GlobalSeed.s y + 12*quartic c z*x^2 + 60*x^4 := by
  change deriv (fun u => dx (g c) (u,y,z)) x = _
  simp (disch := fun_prop) [x1,deriv_fun_add]
  ring

private theorem x3 (c x y z : ℝ) : dx (dx (dx (g c))) (x,y,z) =
    24*quartic c z*x + 240*x^3 := by
  change deriv (fun u => dx (dx (g c)) (u,y,z)) x = _
  simp (disch := fun_prop) [x2,deriv_fun_add]
  ring

private theorem x4 (c x y z : ℝ) : dx (dx (dx (dx (g c)))) (x,y,z) =
    24*quartic c z + 720*x^2 := by
  change deriv (fun u => dx (dx (dx (g c))) (u,y,z)) x = _
  simp (disch := fun_prop) [x3,deriv_fun_add]
  ring

private theorem y1 (c x y z : ℝ) : dy (g c) (x,y,z) = (1+2*y)*x^2/2 := by
  unfold dy g GlobalSeed.s
  simp (disch := fun_prop) [deriv_fun_add]

private theorem z1 (c x y z : ℝ) : dz (g c) (x,y,z) = Real.exp z*x^4 := by
  unfold dz g quartic
  simp (disch := fun_prop) [deriv_fun_add]

private theorem gd_eq (c ε x y z : ℝ) : gd c ε (x,y,z) =
    (x - (GlobalSeed.s y*x + 4*quartic c z*x^3 + 12*x^5),
     y - ((1+2*y)*x^2/2 - ε), z - Real.exp z*x^4) := by
  unfold gd dx dy dz g h GlobalSeed.s quartic
  simp (disch := fun_prop) [deriv_fun_add]
  constructor <;> ring

private theorem h_y (x y z : ℝ) : dy h (x,y,z) = -1 := by simp [dy,h]
private theorem h_z (x y z : ℝ) : dz h (x,y,z) = 0 := by simp [dz,h]
private theorem sharp_formula (c y z : ℝ) : sharp c y z = GlobalSeed.s y := by simp [sharp,x2]
private theorem sig (c z : ℝ) : σ c z = 2 := by norm_num [σ,sharp_formula,s_deriv,h_y]
private theorem field_zero (c z : ℝ) : field c z = (0,0) := by
  norm_num [field,sig,h_y,h_z,sharp_formula,s_deriv]
private theorem phi_zero (c z : ℝ) : phi c z = 0 := by simp [phi,x3]
private theorem psi_quartic (c z : ℝ) : psi c z = quartic c z := by simp [psi,x4]
private theorem kappa_eq (c z : ℝ) : kappa c z = 16*quartic c z := by
  have hy2 : dy (dy h) (0,0,z) = 0 := by
    change deriv (fun u => dy h (0,u,z)) 0 = 0
    simp [h_y]
  have sy2 : deriv (deriv GlobalSeed.s) 0 = 2 := by
    rw [show deriv GlobalSeed.s = fun y => 1+2*y from funext s_deriv]
    simp
  norm_num [kappa,sharp_formula,s_deriv,sig,field_zero,hy2,sy2,phi_zero,psi_quartic]
  ring

private theorem factor_lower (c x y z : ℝ) (hc : c = 0 ∨ c = -2) :
    3/8 ≤ GlobalSeed.s y/2 + quartic c z * x^2 + 2*x^4 := by
  have c2 : -2 ≤ c := by rcases hc with rfl | rfl <;> norm_num
  have coef : -2 ≤ quartic c z := by unfold quartic; linarith [Real.exp_pos z]
  nlinarith [sharp_lower y, mul_nonneg (sub_nonneg.mpr coef) (sq_nonneg x),
    sq_nonneg (x^2-1/2)]

theorem geometry : GeometryStatement := by
  intro c hc
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨x,y,z⟩
    have hp : 0 < GlobalSeed.s y/2 + quartic c z * x^2 + 2*x^4 := by
      linarith [factor_lower c x y z hc]
    have hpₓ : AnalyticAt ℝ (fun p : Point => p.1) (x,y,z) := analyticAt_fst
    have hp₂ : AnalyticAt ℝ (fun p : Point => p.2) (x,y,z) := analyticAt_snd
    have hpᵧ : AnalyticAt ℝ (fun p : Point => p.2.1) (x,y,z) := analyticAt_fst.comp hp₂
    have hp𝓏 : AnalyticAt ℝ (fun p : Point => p.2.2) (x,y,z) := analyticAt_snd.comp hp₂
    have fac : g c (x,y,z) = x^2*(GlobalSeed.s y/2+quartic c z*x^2+2*x^4) := by
      unfold g; dsimp; ring
    refine ⟨?_,?_,?_,?_⟩
    · unfold g GlobalSeed.s quartic; fun_prop
    · exact hpᵧ.neg
    · rw [fac]; exact mul_nonneg (sq_nonneg _) hp.le
    · rw [fac]; simp [hp.ne']
  · intro y z
    simp [x1,y1,z1,sharp_formula,sharp_lower]
  · intro z
    norm_num [sharp_formula,s_deriv,sig,field_zero,phi_zero,psi_quartic,kappa_eq,
      show GlobalSeed.s 0 = 2 by norm_num [GlobalSeed.s]]
  · rintro rfl; norm_num [kappa_eq,quartic]
  · rintro rfl; norm_num [kappa_eq,quartic]

theorem no_cycle : NoCycleStatement := by
  intro c ε he
  rintro ⟨x,y,z⟩
  refine ⟨by rw [gd_eq],?_,?_⟩
  · intro hx
    change x=0 at hx
    subst x
    simp [gd_eq]
  · intro cyc
    by_cases hx : x = 0
    · subst x
      have hy := congrArg (fun p : Point => p.2.1) cyc
      simp [gd_eq] at hy
      linarith
    · let q := gd c ε (x,y,z)
      have hz : q.2.2 < z := by
        change (gd c ε (x,y,z)).2.2 < z
        rw [gd_eq]
        dsimp
        exact sub_lt_self _ (mul_pos (Real.exp_pos z) (by positivity))
      have hz' : (gd c ε q).2.2 ≤ q.2.2 := by
        rw [show q = (q.1,q.2.1,q.2.2) from rfl,gd_eq]
        dsimp
        exact sub_le_self _ (by positivity)
      have same := congrArg (fun p : Point => p.2.2) cyc
      change (gd c ε q).2.2 = z at same
      linarith

example : type_of% geometry = GeometryStatement := rfl
example : type_of% no_cycle = NoCycleStatement := rfl
#print axioms geometry
#print axioms no_cycle

end EoS.R5.CycleObstruction

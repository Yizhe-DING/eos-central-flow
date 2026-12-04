module

public import EoS.R5RobustStatement
public import EoS.R4ActionHomological
public import EoS.R4ActionVariable
public import EoS.R3AverageAlgebra

/- Goal: identify the physical action and cancel the transverse drive in the
   corrected pair law. Progress: scalar identities and second-order jets.
   Next: apply to the geometric pair map on the slaved cone. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeAction

open R3.Action R4.Action
open Filter
open scoped ContDiff Topology

/-- The area in sharpness momentum is the normalized oscillator area times
    the magnitude of the sharpness gradient. -/
theorem physical_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (l u : ℝ) :
    area (a^2*b) (a^2) ((a*u)^2/2 + V (a^2*b) (a^2) l) = a*phaseArea (b,l,u) := by
  have cen : center (a^2*b) (a^2) = center b 1 := by
    unfold center
    congr 2
    field_simp
  have pot : V (a^2*b) (a^2) l = a^2*V b 1 l := by unfold V; ring
  change _ = a*area b 1 _
  rw [(scaling _ _ (mul_pos (sq_pos_of_pos ha) hb) (sq_pos_of_pos ha)).2.2,
    (scaling _ _ hb (by norm_num)).2.2, pot, cen, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have ratio : ((a*u)^2/2+a^2*V b 1 l)/(a^2*b) = (u^2/2+V b 1 l)/b := by field_simp
  rw [ratio,mul_assoc]

/-- The normalized momentum is the physical momentum divided by the slope.
    In particular the center and the zero action are included. -/
theorem action_scale {m q : ℕ} (D : Robust.Data m q) (ε : ℝ) (p : Flat.Pt m q)
    (ha : 0 < Robust.slope D p.1) (hb : 0 < Robust.sigma2 D p.1) :
    Robust.action D ε p = Robust.slope D p.1 * phaseArea (Robust.sigma2 D p.1/2,
      Real.log (Flat.amplitude D.flat ε p/Real.sqrt ε),
      ((D.flat.s p.1-2)/Real.sqrt ε)/Robust.slope D p.1) := by
  let a := Robust.slope D p.1
  let b := Robust.sigma2 D p.1/2
  have normB : a^2*b = Robust.b D p.1 := by dsimp [a,b,Robust.sigma2]; field_simp
  have h := physical_scale (a:=a) (b:=b) ha (by dsimp [b]; positivity)
    (Real.log (Flat.amplitude D.flat ε p/Real.sqrt ε)) (((D.flat.s p.1-2)/Real.sqrt ε)/a)
  have cancel (t : ℝ) : a*(t/a) = t := by field_simp [show a ≠ 0 from ha.ne']
  rw [normB,cancel] at h
  exact h

/-- The even, constant drift of log-amplitude due to normal tilt or stable
    elimination is an exact derivative along the fast oscillator. -/
theorem transverse_drive (p : CircleState) (hp : p ∈ positiveCylinder) :
    fderiv ℝ (fun z : CircleState => Hphase z * z.2.2) p (phaseField p) =
      Hphase p * drive p.1 p.2.1 := by
  obtain ⟨_,hs,_,_,diff⟩ := physical_differentials
  have nh := cylinder_open.mem_nhds hp
  have hh := eval_along ((hs.contDiffAt nh).differentiableAt (by simp)) (phaseField p)
  rw [(diff p hp).2.1] at hh
  have hu : HasDerivAt (fun t => (ray p (phaseField p) t).2.2) (drive p.1 p.2.1) 0 := by
    convert (((hasDerivAt_id (0:ℝ)).mul_const (drive p.1 p.2.1)).const_add p.2.2) using 1
    · rfl
    · simp
  have h := (eval_along (((hs.contDiffAt nh).differentiableAt (by simp)).mul
    (differentiableAt_snd.comp p differentiableAt_snd)) (phaseField p)).unique (hh.mul hu)
  simpa only [ray,zero_smul,add_zero,zero_mul,zero_add,Pi.mul_def,Function.comp_def] using h

/-- Physical correction in the normalized displacement coordinates. The
    coefficient d is the constant in the second-order log-amplitude jet. -/
def correction (G : CircleState → ℝ) (a lam h c w d : ℝ) (p : CircleState) :=
  primitiveArea G a lam h c w p + d * (Hphase p*p.2.2)

theorem correction_rate : ∃ G : CircleState → ℝ, Taylor.Smooth G ∧ ∀ a lam h c w d : ℝ,
    Taylor.Smooth (correction G a lam h c w d) ∧ ∀ p ∈ positiveCylinder,
    fderiv ℝ (correction G a lam h c w d) p (phaseField p) + w*Pphase p +
      Hphase p*(source a lam h c p-d*drive p.1 p.2.1) = rate a lam h c p.1*phaseArea p := by
  obtain ⟨G,sG,dG⟩ := confinement_homological
  refine ⟨G,sG,?_⟩
  intro a lam h c w d
  obtain ⟨sr,dr⟩ := primitive_area_rate G sG dG a lam h c w
  obtain ⟨_,sh,_,_,_⟩ := physical_differentials
  have su : Taylor.Smooth (fun p : CircleState => Hphase p*p.2.2) :=
    sh.mul (contDiff_snd.comp contDiff_snd).contDiffOn
  have st : Taylor.Smooth (correction G a lam h c w d) := sr.add (contDiffOn_const.mul su)
  refine ⟨st,?_⟩
  intro p hp
  have nh := cylinder_open.mem_nhds hp
  have dh := eval_along ((su.contDiffAt nh).differentiableAt (by simp)) (phaseField p)
  rw [transverse_drive p hp] at dh
  have P := (eval_along ((st.contDiffAt nh).differentiableAt (by simp)) (phaseField p)).unique
    ((eval_along ((sr.contDiffAt nh).differentiableAt (by simp)) (phaseField p)).add (dh.const_mul d))
  rw [P]
  linear_combination dr p hp

/-- The coefficient obtained from the moving physical area equals the
    covariant frozen coefficient, with the log-slope transport explicit. -/
theorem kappa_rate {m q : ℕ} (D : Robust.Data m q) (y : Flat.Vec m) :
    let a := Robust.slope D y
    let n := a⁻¹ • Robust.metricGrad D.metric D.flat.s y
    Robust.kappa D y = rate a (Robust.metricHessDiag D.metric D.flat.s y n)
      (Robust.metricHessDiag D.metric (Flat.hV D.flat) y n)
      (4*Flat.psiEff D.flat y-9*(Flat.phi D.flat y)^2) (Robust.sigma2 D y/2) +
      fderiv ℝ (fun z => Real.log (Robust.slope D z)) y (Robust.flowField D y) := by
  dsimp only [Robust.kappa,rate]
  ring

/-- The corrected physical action of a pair has zero first derivative and
    second derivative 4κI. This pointwise jet accepts arbitrary slow speed,
    Hessians, transverse forcing and effective quartic coupling, including
    the collapsed oscillator orbit. -/
theorem corrected_pair_jet : ∃ G : CircleState → ℝ, Taylor.Smooth G ∧
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ lam h c w d adot : ℝ,
    Taylor.Smooth (correction G a lam h c w d) ∧
    ∀ (l u : ℝ) (A B L U : ℝ → ℝ),
    let p : CircleState := (b,l,u)
    let Q := Real.exp (2*l)
    let f := drive b l
    let κ := rate a lam h c b + adot/a
    ContDiffAt ℝ ∞ (fun t => (B t,L t,U t)) 0 →
    Jet2 A a 0 (4*adot) → Jet2 B b 0 (4*w) →
    Jet2 L l (2*a*u) (2*(a^2*f+(lam-a^2)*u^2+2*c*Q+2*d)) →
    Jet2 U u (2*a*f) (2*(-(2*h+(lam+a^2)*Q)*u)) →
    Jet2 (fun t => A t * phaseArea (B t,L t,U t) + t*correction G a lam h c w d (B t,L t,U t))
      (a*phaseArea p) (correction G a lam h c w d p) (4*κ*(a*phaseArea p)) := by
  obtain ⟨G,sG,all_rates⟩ := correction_rate
  refine ⟨G,sG,?_⟩
  intro a b ha hb lam h c w d adot
  obtain ⟨sm,rate_eq⟩ := all_rates a lam h c w d
  refine ⟨sm,?_⟩
  intro l u A B L U p Q f κ sP Aj Bj Lj Uj
  have ar := variable_area_jet Bj hb Lj Uj (by dsimp only [f]; ring)
  have P₀ : (B 0,L 0,U 0) = p := by simp [p,Bj.val0,Lj.val0,Uj.val0]
  have hp : p ∈ positiveCylinder := hb
  let P (t : ℝ) : CircleState := (B t,L t,U t)
  have v := Bj.first.prodMk (Lj.first.prodMk Uj.first)
  have P' : HasDerivAt P ((2*a) • phaseField p) 0 := by
    convert v using 1
    change (2*a) • ((0,u,f) : CircleState) = (0,2*a*u,2*a*f)
    ext <;> simp
  let C := correction G a lam h c w d
  have C' := ((sm.contDiffAt (cylinder_open.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 P' P₀.symm
  have D : HasDerivAt (fun t => C (P t)) ((2*a)*fderiv ℝ C p (phaseField p)) 0 := by
    simpa only [C,map_smul,smul_eq_mul,Function.comp_def] using C'
  have mem : P 0 ∈ positiveCylinder := by change (B 0,L 0,U 0) ∈ _; rwa [P₀]
  have csmooth : ContDiffAt ℝ ∞ C (P 0) := sm.contDiffAt (cylinder_open.mem_nhds mem)
  obtain ⟨e,jet⟩ := Jet2.of_smooth (csmooth.comp 0 sP) D
  have j := (Aj.mul ar).add (Jet2.time.mul jet)
  have eq := rate_eq p hp
  change fderiv ℝ C p (phaseField p) + _ + _ = _ at eq
  simp only [zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add] at j
  change Jet2 _ (a*phaseArea p) (C p) _
  have init : P 0 = p := P₀
  simp only [Function.comp_apply,init] at j
  convert j using 1 <;> try rfl
  dsimp only [κ,Q,f,p,R4.Action.source] at *
  have tr : 4*(rate a lam h c b+adot/a)*(a*phaseArea (b,l,u)) =
      4*a*(rate a lam h c b*phaseArea (b,l,u))+4*adot*phaseArea (b,l,u) := by
    field_simp [ha.ne']
  rw [tr]
  linear_combination -(4*a)*eq

#print axioms physical_scale
#print axioms action_scale
#print axioms transverse_drive
#print axioms correction_rate
#print axioms kappa_rate
#print axioms corrected_pair_jet
end EoS.R5.ConeAction

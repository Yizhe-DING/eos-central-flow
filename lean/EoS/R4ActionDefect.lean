module

public import EoS.R4ActionAreaJets
@[expose] public section
noncomputable section
namespace EoS.R4.Action

open EoS.R3.Action Set Filter
open scoped ContDiff Topology

def domain (lam h C D : ℝ) : Set Param :=
  {y | y.2.1 ≠ 0 ∧ (scaled lam h C D y.1 y.2).1 ≠ 0 ∧ (pair lam h C D y.1 y.2).1 ≠ 0}

theorem domain_open (lam h C D : ℝ) : IsOpen (domain lam h C D) := by
  change IsOpen ({y : Param | y.2.1 ≠ 0} ∩ ({y | (scaled lam h C D y.1 y.2).1 ≠ 0} ∩ {y | (pair lam h C D y.1 y.2).1 ≠ 0}))
  exact (isOpen_ne_fun (by fun_prop) continuous_const).inter
    ((isOpen_ne_fun (by unfold scaled; fun_prop) continuous_const).inter
      (isOpen_ne_fun (by unfold pair scaled; fun_prop) continuous_const))

theorem domain_zero (lam h C D : ℝ) (p : Phase) (hn : p.1 ≠ 0) : (0,p) ∈ domain lam h C D := by
  simp [domain,scaled,pair,hn]

theorem smooth_frame {U : Set Param} {g : Param → Phase} (s : ContDiffOn ℝ ∞ g U)
    (nz : ∀ y ∈ U, (g y).1 ≠ 0) : ContDiffOn ℝ ∞ (fun y => frame (g y)) U := by
  exact contDiffOn_const.prodMk ((s.fst.log nz).prodMk s.snd)

theorem smooth_area {U : Set Param} {g : Param → Phase} (sg : ContDiffOn ℝ ∞ g U)
    (nz : ∀ y ∈ U, (g y).1 ≠ 0) : ContDiffOn ℝ ∞ (fun y => oscArea (g y)) U :=
  physical_differentials.1.comp (smooth_frame sg nz) (fun y _ => frame_in (g y))

theorem smooth_corr {U : Set Param} {g : Param → Phase} (sg : ContDiffOn ℝ ∞ g U)
    (nz : ∀ y ∈ U, (g y).1 ≠ 0) {R : CircleState → ℝ} (sR : Taylor.Smooth R) (C : ℝ) :
    ContDiffOn ℝ ∞ (fun y => correction R C (g y)) U := by
  have a := sR.comp (smooth_frame sg nz) (fun y _ => frame_in (g y))
  have b := physical_differentials.2.1.comp (smooth_frame sg nz) (fun y _ => frame_in (g y))
  have c := sg.fst
  have sf : ContDiffOn ℝ ∞ (fun y => force (g y).1) U := by unfold force; fun_prop
  exact a.sub (((((b.mul sf).mul contDiffOn_const).mul c).div_const 2))

def defect (lam h C D : ℝ) (R : CircleState → ℝ) (y : Param) :=
  let p := y.2
  let d := pair lam h C D y.1 p
  let κ := normalizedRate lam h C D
  (oscArea d + y.1*correction R C d) -
     Real.exp (2*κ*y.1^2)*(oscArea p+y.1*correction R C p)

theorem defect_smooth (lam h C D : ℝ) {R : CircleState → ℝ} (sR : Taylor.Smooth R) :
    ContDiffOn ℝ ∞ (defect lam h C D R) (domain lam h C D) := by
  let U := domain lam h C D
  let g (y : Param) := pair lam h C D y.1 y.2
  have s : ContDiffOn ℝ ∞ g U := by unfold g pair scaled; fun_prop
  have hn : ∀ y ∈ U, (g y).1 ≠ 0 := fun _ h => h.2.2
  have h0 : ∀ y ∈ U, y.2.1 ≠ 0 := fun _ h => h.1
  have df := smooth_area s hn
  have cf := smooth_corr s hn sR C
  have di := smooth_area contDiffOn_snd h0
  have ci := smooth_corr contDiffOn_snd h0 sR C
  exact (df.add (contDiffOn_fst.mul cf)).sub ((by fun_prop : ContDiffOn ℝ ∞
    (fun y : Param => Real.exp (2*normalizedRate lam h C D*y.1^2)) U).mul (di.add (contDiffOn_fst.mul ci)))

theorem defect_flat (lam h φ ψ : ℝ) {R : CircleState → ℝ} (sR : Taylor.Smooth R)
    (dr : ∀ p ∈ positiveCylinder, (1:ℝ)*fderiv ℝ R p (phaseField p) + 0*Pphase p +
      Hphase p*source 1 lam h (4*ψ-9*φ^2) p =
      ((2*(1:ℝ)^2-lam+16*ψ-36*φ^2)*p.1-h)*phaseArea p)
    (p : Phase) (nz : p.1 ≠ 0) (j : ℕ) (hj : j<3) :
    timeJet j (defect lam h (3*φ) (4*ψ) R) (0,p)=0 := by
  let C := 3*φ
  let D := 4*ψ
  let κ := normalizedRate lam h C D
  let P (t : ℝ) := pair lam h C D t p
  let E (t : ℝ) := oscArea (P t)
  let χ (t : ℝ) := correction R C (P t)
  have po : P 0=p := pair_zero .. 
  have F := pair_area_jet lam h C D p nz
  obtain ⟨hl,hu⟩ := pair_jets lam h C D p nz
  let e := phaseField (frame p)
  have force_eq : drive 1 (Real.log p.1)=force p.1 := by rw [drive,exp_log_sq nz,force]
  have dp : HasDerivAt (fun t => frame (P t)) ((2:ℝ) • e) 0 := by
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).prodMk (hl.first.prodMk hu.first) using 1
    all_goals first | rfl | simp [e,frame,phaseField,Prod.smul_mk,smul_eq_mul,force_eq]
  have ni := cylinder_open.mem_nhds (frame_in p)
  have hr := ((sR.contDiffAt ni).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dp (by rw [po])
  have hh := ((physical_differentials.2.1.contDiffAt ni).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dp (by rw [po])
  rw [map_smul,(physical_differentials.2.2.2.2 _ (frame_in p)).2.1,smul_zero] at hh
  rw [map_smul,smul_eq_mul] at hr
  have amp := pair_amp_first lam h C D p
  have ff := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((amp.pow 2).div_const 2)
  have cc := hr.sub ((((hh.mul ff).mul_const C).mul amp).div_const 2)
  change HasDerivAt χ _ 0 at cc
  have zU := domain_zero lam h C D p nz
  have sP : ContDiffOn ℝ ∞ (fun y : Param => pair lam h C D y.1 y.2) (domain lam h C D) := by unfold pair scaled; fun_prop
  have sc := smooth_corr sP (fun _ h => h.2.2) sR C
  have ct : ContDiffAt ℝ ∞ χ 0 :=
    (sc.contDiffAt ((domain_open ..).mem_nhds zU)).comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨_,X⟩ := Jet2.of_smooth ct cc
  let T := Jet2.time
  let gain := (((Jet2.const (2*κ)).mul T.sq).exp)
  let full := (F.add (T.mul X)).sub (gain.mul ((Jet2.const (oscArea p)).add (T.mul (Jet2.const (correction R C p)))))
  have rate := dr (frame p) (frame_in p)
  have val : Jet2 (fun t => defect lam h C D R (t,p)) 0 0 0 := by
    convert full using 1
    all_goals try rfl
    all_goals simp only [χ,P,pair_zero,zero_mul,mul_zero,zero_add,add_zero,sub_self,one_mul,mul_one,one_pow,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,Real.exp_zero,Pi.sub_apply,Pi.mul_apply,Function.comp_apply,Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    dsimp only [frame,phaseArea] at rate
    simp only [one_mul,one_pow,zero_mul] at rate
    have eqR : fderiv ℝ R (frame p) e =
        (2-lam+16*ψ-36*φ^2-h)*oscArea p - Hphase (frame p)*source 1 lam h (4*ψ-9*φ^2) (frame p) := by
      change fderiv ℝ R (frame p) (phaseField (frame p)) = _
      dsimp only [oscArea,frame,phaseArea]
      linarith only [rate]
    rw [eqR]
    dsimp only [source,normalizedRate,κ,pairJU,pairJL,correction,frame,oscArea,force,C,D,Function.comp_def]
    rw [exp_log_sq nz]
    unfold drive
    rw [exp_log_sq nz]
    ring
  have op := domain_open lam h C D
  have ss := defect_smooth lam h C D sR
  interval_cases j
  · exact val.val0
  · exact (timeJet_deriv op ss 0 0 p zU).unique val.first
  · have near : (fun t => timeJet 1 (defect lam h C D R) (t,p)) =ᶠ[𝓝 0]
        deriv (fun t => defect lam h C D R (t,p)) := by
      have openT : IsOpen {t : ℝ | (t,p) ∈ domain lam h C D} := op.preimage (continuous_id.prodMk continuous_const)
      filter_upwards [openT.mem_nhds zU] with t ht using (timeJet_deriv op ss 0 t p ht).deriv.symm
    exact ((timeJet_deriv op ss 1 0 p zU).congr_of_eventuallyEq near.symm).unique val.second
end EoS.R4.Action

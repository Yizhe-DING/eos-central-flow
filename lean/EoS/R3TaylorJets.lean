module

public import EoS.R3TaylorTools

@[expose] public section
noncomputable section
namespace EoS.R3.Action.Taylor

open Set Filter
open scoped ContDiff Topology

abbrev Smooth (g : CircleState → ℝ) := ContDiffOn ℝ ∞ g positiveCylinder

private theorem cyl_open : IsOpen positiveCylinder := isOpen_lt continuous_const continuous_fst

theorem coef_smooth (g : CircleState → ℝ) (hg : Smooth g) :
    ContDiffOn ℝ ∞ (fun x : Param => g (initial x.2)) domain :=
  hg.comp (by unfold initial; fun_prop) (fun _ hx => hx.1)

theorem pull_smooth (g : CircleState → ℝ) (hg : Smooth g) :
    ContDiffOn ℝ ∞ (fun x : Param => g (path x.1 x.2)) domain :=
  hg.comp (by unfold path drive; fun_prop) (fun _ hx => hx.2)

private theorem pull_deriv (g : CircleState → ℝ) (hg : Smooth g) {s : ℝ} (p : Tests)
    (hs : 0 < (path s p).1) :
    HasDerivAt (fun r => g (path r p)) (fderiv ℝ g (path s p) (vel s p)) s :=
  ((hg.contDiffAt (cyl_open.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    s (path_deriv s p)

def energyRate (h P : CircleState → ℝ) (p : Tests) :=
  p 4*P (initial p) + h (initial p)*(-drive (p 0) (p 1)*p 5+p 2*p 6+
    (p 3)^2*(Real.exp (2*p 1)*(p 2)^2+(drive (p 0) (p 1))^2)/2)

def fdef (h P : CircleState → ℝ) (x : Param) :=
  phaseArea (path x.1 x.2)-phaseArea (initial x.2)-x.1^2*energyRate h P x.2
def cdef (C P : CircleState → ℝ) (x : Param) :=
  C (path x.1 x.2)-C (initial x.2)+x.1*x.2 3*P (initial x.2)
def weight (h : CircleState → ℝ) (y : CircleState) := h y*K y.1 y.2.1 y.2.2
def ddef (h : CircleState → ℝ) (x : Param) :=
  weight h (path x.1 x.2)-weight h (initial x.2)-
    x.1*x.2 3*h (initial x.2)*flowK (x.2 0) (x.2 1) (x.2 2)

theorem weight_smooth {h : CircleState → ℝ} (hh : Smooth h) : Smooth (weight h) :=
  hh.mul (by unfold K drive; fun_prop)

theorem fsmooth {h P : CircleState → ℝ} (hF : Smooth phaseArea) (hh : Smooth h) (hP : Smooth P) :
    ContDiffOn ℝ ∞ (fdef h P) domain := by
  have sh := coef_smooth h hh
  have sp := coef_smooth P hP
  have sF := coef_smooth _ hF
  have pF := pull_smooth _ hF
  apply (pF.sub sF).sub
  apply ContDiffOn.mul (by fun_prop)
  unfold energyRate
  apply ContDiffOn.add
  · exact (show ContDiffOn ℝ ∞ (fun x : Param => x.2 4) domain by fun_prop).mul sp
  · exact sh.mul (by unfold drive; fun_prop)

theorem csmooth {C P : CircleState → ℝ} (hC : Smooth C) (hP : Smooth P) :
    ContDiffOn ℝ ∞ (cdef C P) domain := by
  have sC := coef_smooth C hC
  have pC := pull_smooth C hC
  have sp := coef_smooth P hP
  exact (pC.sub sC).add ((show ContDiffOn ℝ ∞ (fun x : Param => x.1*x.2 3) domain by fun_prop).mul sp)

theorem dsmooth {h : CircleState → ℝ} (hh : Smooth h) : ContDiffOn ℝ ∞ (ddef h) domain := by
  have sw := coef_smooth _ (weight_smooth hh)
  have pw := pull_smooth _ (weight_smooth hh)
  have sh := coef_smooth _ hh
  exact (pw.sub sw).sub ((((show ContDiffOn ℝ ∞ (fun x : Param => x.1*x.2 3) domain by fun_prop).mul sh)).mul (by unfold flowK drive; fun_prop))

private theorem at_zero (p : Tests) (hp : 0 < p 0) : (0,p) ∈ domain := by
  change _ ∧ 0 < (path 0 p).1
  simpa only [path_zero, initial] using And.intro hp hp

theorem cflat {C P : CircleState → ℝ} (hC : Smooth C) (hP : Smooth P)
    (hc : ∀ y ∈ positiveCylinder, fderiv ℝ C y (phaseField y) = -P y)
    (p : Tests) (hp : 0 < p 0) (j : ℕ) (hj : j < 2) : jet j (cdef C P) (0,p) = 0 := by
  interval_cases j
  · simp [jet,cdef,path_zero]
  · have hs := at_zero p hp
    have d := pull_deriv C hC (s:=0) p hs.2
    rw [path_zero,vel_zero,map_smul,hc _ hp] at d
    have z := (d.sub_const (C (initial p))).add (((hasDerivAt_id (0:ℝ)).mul_const (p 3)).mul_const (P (initial p)))
    have eq := (jet_deriv (csmooth hC hP) 0 0 p hs).unique z
    simpa [smul_eq_mul] using eq

private theorem components (p : Tests) :
    HasDerivAt (fun r => (path r p).1) 0 0 ∧
    HasDerivAt (fun r => (path r p).2.1) (p 3*p 2) 0 ∧
    HasDerivAt (fun r => (path r p).2.2) (p 3*drive (p 0) (p 1)) 0 := by
  let d := hasDerivAt_id (0:ℝ)
  have B := (((d.pow 2).mul_const (p 4)).const_add (p 0))
  have L := ((((d.mul_const (p 3)).mul_const (p 2)).const_add (p 1)).add ((d.pow 2).mul_const (p 5)))
  have U := ((((d.mul_const (p 3)).mul_const (drive (p 0) (p 1))).const_add (p 2)).add ((d.pow 2).mul_const (p 6)))
  refine ⟨?_,?_,?_⟩
  · simpa [path] using B
  · simpa [path,Pi.add_def] using L
  · simpa [path,Pi.add_def] using U

private theorem driveD (p : Tests) :
    HasDerivAt (fun r => drive (path r p).1 (path r p).2.1)
      (-Real.exp (2*p 1)*(p 3*p 2)) 0 := by
  obtain ⟨B,L,_⟩ := components p
  convert B.sub (((L.const_mul 2).exp).div_const 2) using 1
  · rfl
  · rw [path_zero]
    dsimp [initial]
    ring

theorem dflat {h : CircleState → ℝ} (hh : Smooth h)
    (hx : ∀ y ∈ positiveCylinder, fderiv ℝ h y (phaseField y) = 0)
    (p : Tests) (hp : 0 < p 0) (j : ℕ) (hj : j < 2) : jet j (ddef h) (0,p) = 0 := by
  interval_cases j
  · simp [jet,ddef,path_zero]
  · have hs := at_zero p hp
    have dh := pull_deriv h hh (s:=0) p hs.2
    rw [path_zero,vel_zero,map_smul,hx _ hp,smul_zero] at dh
    obtain ⟨_,_,du⟩ := components p
    have dk := ((du.pow 3).div_const 6).sub ((du.mul (driveD p)).div_const 2)
    have z := (((dh.mul dk).sub_const (weight h (initial p)))).sub
      (((((hasDerivAt_id (0:ℝ)).mul_const (p 3)).mul_const (h (initial p))).mul_const
        (flowK (p 0) (p 1) (p 2))))
    have eq := (jet_deriv (dsmooth hh) 0 0 p hs).unique z
    rw [eq]
    simp [path_zero,initial,flowK]
    ring

private def fprime (h P : CircleState → ℝ) (s : ℝ) (p : Tests) :=
  let y := path s p
  let d := vel s p
  P y*d.1 + h y*(-drive y.1 y.2.1*d.2.1+y.2.2*d.2.2)-2*s*energyRate h P p

private theorem jet_one (h P : CircleState → ℝ) (hF : Smooth phaseArea) (hh : Smooth h) (hP : Smooth P)
    (heq : ∀ y ∈ positiveCylinder, ∀ e : CircleState, fderiv ℝ phaseArea y e =
      P y*e.1+h y*(-drive y.1 y.2.1*e.2.1+y.2.2*e.2.2)) {s : ℝ} (p : Tests)
    (hs : (s,p) ∈ domain) : jet 1 (fdef h P) (s,p) = fprime h P s p := by
  have d := pull_deriv phaseArea hF (s:=s) p hs.2
  rw [heq _ hs.2] at d
  have z := (d.sub_const (phaseArea (initial p))).sub (((hasDerivAt_id s).pow 2).mul_const (energyRate h P p))
  have eq := (jet_deriv (fsmooth hF hh hP) 0 s p hs).unique z
  simpa [fprime] using eq

theorem fflat {h P : CircleState → ℝ} (hF : Smooth phaseArea) (hh : Smooth h) (hP : Smooth P)
    (heq : ∀ y ∈ positiveCylinder, ∀ e : CircleState, fderiv ℝ phaseArea y e =
      P y*e.1+h y*(-drive y.1 y.2.1*e.2.1+y.2.2*e.2.2))
    (p : Tests) (hp : 0 < p 0) (j : ℕ) (hj : j < 3) : jet j (fdef h P) (0,p) = 0 := by
  have hs := at_zero p hp
  interval_cases j
  · simp [jet,fdef,path_zero]
  · rw [jet_one h P hF hh hP heq p hs]
    simp only [fprime,path_zero,initial,vel, mul_zero,zero_mul,add_zero,zero_add,sub_zero]
    ring
  · have d := jet_deriv (fsmooth hF hh hP) 1 0 p hs
    have eq : (fun r => jet 1 (fdef h P) (r,p)) =ᶠ[𝓝 0] (fun r => fprime h P r p) := by
      have openS : IsOpen {r : ℝ | (r,p) ∈ domain} :=
        domain_open.preimage (continuous_id.prodMk continuous_const)
      filter_upwards [openS.mem_nhds hs] with r hr using jet_one h P hF hh hP heq p hr
    have dp := pull_deriv P hP (s:=0) p hs.2
    have dh := pull_deriv h hh (s:=0) p hs.2
    obtain ⟨_,_,du⟩ := components p
    let x := hasDerivAt_id (0:ℝ)
    have dvb := (x.const_mul 2).mul_const (p 4)
    have dvl := ((x.const_mul 2).mul_const (p 5)).const_add (p 3*p 2)
    have dvu := ((x.const_mul 2).mul_const (p 6)).const_add (p 3*drive (p 0) (p 1))
    have z := ((dp.mul dvb).add (dh.mul (((driveD p).neg.mul dvl).add (du.mul dvu)))).sub
      ((x.const_mul 2).mul_const (energyRate h P p))
    have eq' := (d.congr_of_eventuallyEq eq.symm).unique z
    rw [eq']
    simp [path_zero,initial,vel,energyRate]
    ring

end EoS.R3.Action.Taylor

module

public import EoS.R4CycleBranch

@[expose] public section
noncomputable section
namespace EoS.R4.Branch
open Filter Topology
open scoped ContDiff

def dx (f : Plane → ℝ) (p : Plane) := fderiv ℝ f p (1,0)
def dy (f : Plane → ℝ) (p : Plane) := fderiv ℝ f p (0,1)

theorem dx_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dx f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem dy_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dy f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem dx_slice {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (x r : ℝ) :
    HasDerivAt (fun v => f (v,r)) (dx f (x,r)) x :=
  ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x r))

theorem dy_slice {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (x r : ℝ) :
    HasDerivAt (fun v => f (x,v)) (dy f (x,r)) r :=
  ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt r
    ((hasDerivAt_const r x).prodMk (hasDerivAt_id r))

theorem coordinate (f : Plane →L[ℝ] ℝ) (v w : ℝ) :
    f (v,w) = v*f (1,0)+w*f (0,1) := by
  change _ = v • f (1,0)+w • f (0,1)
  rw [←f.map_smul,←f.map_smul,←map_add]
  congr 1; ext <;> simp

theorem mult_dx (D : Data) (x r : ℝ) : dx (mult D) (x,r) =
    -3*slice D.φ r-8*slice D.ψ r*x-15*x^2*rem D (x,r)-
    9*x^3*bx D (x,r)-x^4*dx (bx D) (x,r) := by
  let X := hasDerivAt_id x
  have B := dx_slice (rem_smooth D) x r
  have Bx := dx_slice (bx_smooth D) x r
  have H := ((((hasDerivAt_const x (1-slice D.s r)).sub (X.const_mul (3*slice D.φ r))).sub
    ((X.pow 2).const_mul (4*slice D.ψ r))).sub (((X.pow 3).const_mul 5).mul B)).sub ((X.pow 4).mul Bx)
  have f : HasDerivAt (fun u => mult D (u,r)) _ x := H
  rw [←(dx_slice (smooth_mult D) x r).deriv,f.deriv]
  simp only [Pi.pow_apply,id_eq,dx,bx]; ring

theorem values (D : Data) :
    mult D (0,0) = -1 ∧ dx (mult D) (0,0)= -3*slice D.φ 0 ∧
    dy (mult D) (0,0) = -slope D 0 ∧ dx (dx (mult D)) (0,0)= -8*slice D.ψ 0 ∧
    normalForce D (0,0)=slope D 0/2 ∧ dy (normalForce D) (0,0)=rr D.s 0/2 := by
  have M : (fun r : ℝ => mult D (0,r)) = fun r => 1-slice D.s r := by funext r; simp [mult]
  have F : (fun r : ℝ => normalForce D (0,r)) = fun r => deriv (slice D.s) r/2 := by funext r; simp [normalForce]
  have ds := ((slice_smooth D.smoothS).differentiable (by simp) 0).hasDerivAt
  have d2s := ((deriv_smooth D.smoothS).differentiable (by simp) 0).hasDerivAt
  refine ⟨by norm_num [mult,slice,D.sheet],by simp [mult_dx],?_,?_,by simp [normalForce,slope],?_⟩
  · rw [←(dy_slice (smooth_mult D) 0 0).deriv,M,(ds.const_sub 1).deriv]; rfl
  · let X := hasDerivAt_id (0:ℝ)
    have B := dx_slice (rem_smooth D) 0 0
    have Bx := dx_slice (bx_smooth D) 0 0
    have Bxx := dx_slice (dx_smooth (bx_smooth D)) 0 0
    have H := ((((hasDerivAt_const (0:ℝ) (-3*slice D.φ 0)).sub (X.const_mul (8*slice D.ψ 0))).sub
      (((X.pow 2).const_mul 15).mul B)).sub (((X.pow 3).const_mul 9).mul Bx)).sub ((X.pow 4).mul Bxx)
    rw [←(dx_slice (dx_smooth (smooth_mult D)) 0 0).deriv]
    simp_rw [mult_dx]
    have H' : HasDerivAt (fun v => -3*slice D.φ 0-8*slice D.ψ 0*v-15*v^2*rem D (v,0)-9*v^3*bx D (v,0)-v^4*dx (bx D) (v,0)) _ 0 := H
    rw [H'.deriv]; simp
  · rw [←(dy_slice (smooth_force D) 0 0).deriv,F,(d2s.div_const 2).deriv]; rfl

def m1 (D : Data) (p : Plane) := dx (mult D) p/mult D p
def m2 (D : Data) (p : Plane) :=
  -(1+p.1*m1 D p)*dy (normalForce D) p+
    dy (mult D) p*(2*normalForce D p+p.1*dx (normalForce D) p)/mult D p
def h2 (D : Data) (p : Plane) := -(1+p.1*m1 D p)*deriv (deriv (slice D.h)) p.2
def ratio (D : Data) (ε : ℝ) (p : Plane) :=
    1+p.1*m1 D p+p.1^2*m2 D p+ε*h2 D p

theorem ratio_data (D : Data) :
    ContDiffAt ℝ ∞ (m1 D) (0,0) ∧ ContinuousAt (m2 D) (0,0) ∧
    ContinuousAt (h2 D) (0,0) ∧ m1 D (0,0)=3*slice D.φ 0 ∧
    dx (m1 D) (0,0)=8*slice D.ψ 0-9*(slice D.φ 0)^2 ∧
    m2 D (0,0)=(slope D 0)^2-rr D.s 0/2 ∧ h2 D (0,0)= -rr D.h 0 := by
  obtain ⟨m,mx,mr,mxx,f,fr⟩ := values D
  have sm := smooth_mult D
  have sf := smooth_force D
  have h2s := (contDiff_infty_iff_deriv.mp (deriv_smooth D.smoothH)).2
  have nz : mult D (0,0) ≠ 0 := m ▸ (by norm_num)
  have s1 : ContDiffAt ℝ ∞ (m1 D) (0,0) := (dx_smooth sm).contDiffAt.div sm.contDiffAt nz
  have hc := h2s.continuous
  have cont1 := s1.continuousAt
  have sr := (dy_smooth sm).continuous
  have fr' := (dy_smooth sf).continuous
  have fx := (dx_smooth sf).continuous
  have fc := sf.continuous
  have mc := sm.continuous
  refine ⟨s1,by unfold m2; fun_prop (disch := assumption),by unfold h2; fun_prop (disch := assumption),?_,?_,?_,?_⟩
  · simp [m1,mx,m]
  · have K := dx_slice (dx_smooth sm) 0 0
    have M := dx_slice sm 0 0
    have J : HasDerivAt (fun v => dx (mult D) (v,0)/mult D (v,0)) _ 0 := K.div M nz
    have d := (s1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f:=fun v : ℝ => (v,(0:ℝ))) (0:ℝ)
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ)))
    change HasDerivAt (fun x => m1 D (x,0)) (dx (m1 D) (0,0)) 0 at d
    rw [←d.deriv]
    change deriv (fun v => dx (mult D) (v,0)/mult D (v,0)) 0=_
    rw [J.deriv,m,mx,mxx]; ring
  · simp [m2,fr,mr,f,m]; ring
  · simp [h2,rr]

/-- Entries of a real two-dimensional derivative in Cartesian coordinates. -/
def entries (A : Plane →L[ℝ] Plane) : ℝ × ℝ × ℝ × ℝ :=
  ((A (1,0)).1,(A (0,1)).1,(A (1,0)).2,(A (0,1)).2)
def det (A : Plane →L[ℝ] Plane) := (A (1,0)).1*(A (0,1)).2-(A (0,1)).1*(A (1,0)).2

theorem det_comp (A B : Plane →L[ℝ] Plane) : det (A ∘L B)=det A*det B := by
  have coord (p : Plane) : A p=p.1 • A (1,0)+p.2 • A (0,1) := by
    rw [←A.map_smul,←A.map_smul,←map_add]; congr 1; ext <;> simp
  simp only [det,ContinuousLinearMap.comp_apply,coord (B (1,0)),coord (B (0,1)),Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

theorem smooth_planar (D : Data) (ε : ℝ) : ContDiff ℝ ∞ (planar D ε) := by
  have hh := deriv_smooth D.smoothH
  have hm := smooth_mult D
  have hf := smooth_force D
  have h : planar D ε = fun p : Plane => (p.1*mult D p,p.2-ε*deriv (slice D.h) p.2-p.1^2*normalForce D p) :=
    funext fun p => step D ε p.1 p.2
  rw [h]; fun_prop (disch := assumption)

theorem det_step (D : Data) (ε : ℝ) (p : Plane) (nz : mult D p ≠ 0) :
    det (fderiv ℝ (planar D ε) p)=mult D p*ratio D ε p := by
  obtain ⟨x,r⟩ := p
  have X := hasFDerivAt_fst (𝕜:=ℝ) (p:=(x,r))
  have Y := hasFDerivAt_snd (𝕜:=ℝ) (p:=(x,r))
  have M := ((smooth_mult D).differentiable (by simp) (x,r)).hasFDerivAt
  have F := ((smooth_force D).differentiable (by simp) (x,r)).hasFDerivAt
  have H := ((deriv_smooth D.smoothH).differentiable (by simp) r).hasDerivAt
  have P := (X.mul M).prodMk ((Y.sub ((H.hasFDerivAt.comp (x,r) Y).const_mul ε)).sub ((X.mul X).mul F))
  have full := P.congr_of_eventuallyEq (f₁:=planar D ε) (.of_forall fun p => by
    obtain ⟨v,w⟩ := p
    rw [step]; simp [sq])
  rw [full.fderiv]
  simp [det,ratio,m1,m2,h2,dx,dy]
  field_simp [nz]; ring

end EoS.R4.Branch

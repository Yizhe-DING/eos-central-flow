module

public import EoS.R4Projection
public import EoS.R4ColdStatement
@[expose] public section
noncomputable section
namespace EoS.R4.Cold

open Set Filter
open scoped ContDiff Topology

/-- z, x/t, r/t, ε/N, x²/N, N/t², where N=ε+x² and t²=ε+x²+r².
They can be varied independently when taking the single Taylor derivative in t. -/
abbrev Ratios := Fin 6 → ℝ
abbrev Chart := ℝ × Ratios
def xy (w : Chart) : Plane := (w.1*w.2 2,w.2 0)
def xyz (w : Chart) : ℝ × Plane := (w.1*w.2 1,xy w)

def cubic (D : Data) (z : ℝ) := 3*D.φ (0,z)

def multRate (D : Data) (w : Chart) :=
  let t := w.1
  let X := w.2 1
  let y := xy w
  let p := xyz w
  meanSlope D y*w.2 2 + 3*D.φ y*X + 4*t*D.ψ y*X^2 +
    5*t^2*D.B p*X^3+t^3*(fderiv ℝ D.B p (1,0,0))*X^4

def valleyRate (D : Data) (dir : (Plane → ℝ) → Plane → ℝ) (v : ℝ × Plane) (w : Chart) :=
  let t := w.1
  let X := w.2 1
  let y := xy w
  let p := xyz w
  (-(w.2 3*dir D.h y + w.2 4*(dir D.s y/2 + t*X*dir D.φ y +
    t^2*X^2*dir D.ψ y+t^3*X^3*(fderiv ℝ D.B p v))))

def rRate (D : Data) := valleyRate D pr (0,1,0)
def zRate (D : Data) := valleyRate D pz (0,0,1)

def mult (D : Data) (w : Chart) := 1+w.1*multRate D w
def nextZ (D : Data) (w : Chart) := w.2 0 + w.1^2*w.2 5*zRate D w
def g₀ (D : Data) (p : Ratios) := p 3*beta D (p 0) - p 4/2
def g₁ (D : Data) (w : Chart) := w.2 3*beta D (nextZ D w)-w.2 4*(mult D w)^2/2

/-- Energy increment divided by N, after moving the term involving the initial
log-amplitude to the other side. This expression extends to e=q=n=0. -/
def energyJet (D : Data) (w : Chart) :=
  let t := w.1
  let p := w.2
  let m := t*multRate D w
  let R := rRate D w
  t*p 2*R+t^2*p 5*R^2/2+p 4*(2*m+m^2)/4 -
    p 3*beta D (nextZ D w)*Real.log (mult D w) +
    t*p 1*(cubic D (nextZ D w)*mult D w*g₁ D w+cubic D (p 0)*g₀ D p)/2

@[fun_prop] theorem cubic_smooth (D : Data) : ContDiff ℝ ∞ (cubic D) := by
  have sm := D.smoothPhi
  unfold cubic; fun_prop

@[fun_prop] theorem rate_smooth (D : Data) : ContDiff ℝ ∞ (multRate D) := by
  have a := mean_smooth D
  have b := D.smoothPhi
  have c := D.smoothPsi
  have d := D.smoothB
  have df := D.smoothB.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  unfold multRate xyz xy; fun_prop

theorem valley_smooth (D : Data) (d : (Plane → ℝ) → Plane → ℝ) (v : ℝ × Plane)
    (diff : ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (d f)) :
    ContDiff ℝ ∞ (valleyRate D d v) := by
  have H := diff _ D.smoothH
  have S := diff _ D.smoothS
  have F := diff _ D.smoothPhi
  have P := diff _ D.smoothPsi
  have df := D.smoothB.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  unfold valleyRate xyz xy; fun_prop

@[fun_prop] theorem r_smooth (D : Data) : ContDiff ℝ ∞ (rRate D) :=
  valley_smooth D pr _ (fun _ s => pr_smooth s)
@[fun_prop] theorem z_smooth (D : Data) : ContDiff ℝ ∞ (zRate D) :=
  valley_smooth D pz _ (fun _ s => pz_smooth s)
@[fun_prop] theorem mult_smooth (D : Data) : ContDiff ℝ ∞ (mult D) := by unfold mult; fun_prop
@[fun_prop] theorem nz_smooth (D : Data) : ContDiff ℝ ∞ (nextZ D) := by unfold nextZ; fun_prop
@[fun_prop] theorem g_smooth (D : Data) : ContDiff ℝ ∞ (g₁ D) := by unfold g₁; fun_prop

def valid (D : Data) : Set Chart := {w | 0 < mult D w}
theorem valid_open (D : Data) : IsOpen (valid D) := isOpen_lt continuous_const (mult_smooth D).continuous

theorem energy_smooth (D : Data) : ContDiffOn ℝ ∞ (energyJet D) (valid D) := by
  have logS := (mult_smooth D).contDiffOn.log (s:=valid D) (fun (w : Chart) (hw : w∈valid D) =>
    (show 0<mult D w from hw).ne')
  unfold energyJet g₀
  dsimp only
  fun_prop (disch := intros w hw; exact (show 0<mult D w from hw).ne')

theorem rates_zero (D : Data) (p : Ratios) :
    multRate D (0,p)=slope D (p 0)*p 2+cubic D (p 0)*p 1 ∧
    rRate D (0,p)=slope D (p 0)*g₀ D p ∧ zRate D (0,p)=p 3*speed D (p 0) := by
  simp only [multRate,xy,mul_zero,zero_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    add_zero,mean_sheet,rRate,zRate,valleyRate,s_pz_zero,cubic,g₀,←slope_pr,←h_pr]
  unfold beta
  rw [speed_pz]
  field_simp [(slope_pos D _).ne']
  simp only [true_and]
  ring
  trivial

@[simp] theorem mult_zero (D : Data) (p : Ratios) : mult D (0,p)=1 := by simp [mult]
@[simp] theorem nextZ_zero (D : Data) (p : Ratios) : nextZ D (0,p)=p 0 := by simp [nextZ]
@[simp] theorem g_zero (D : Data) (p : Ratios) : g₁ D (0,p)=g₀ D p := by simp [g₁,g₀]
@[simp] theorem energy_zero (D : Data) (p : Ratios) : energyJet D (0,p)=0 := by simp [energyJet]
theorem physical_step (D : Data) (ε t x r z : ℝ) (he : 0<ε) (ht : t ≠ 0) (hn : ε+x^2 ≠ 0) :
    let N := ε+x^2
    let p : Ratios := ![z,x/t,r/t,ε/N,x^2/N,N/t^2]
    let q := gd D ε ⟨x,r,z⟩
    q.x= -x*mult D (t,p) ∧ q.r=r+N*rRate D (t,p) ∧ q.z=z+N*zRate D (t,p) ∧
      nextZ D (t,p)=q.z := by
  dsimp only
  let N := ε+x^2
  let p : Ratios := ![z,x/t,r/t,ε/N,x^2/N,N/t^2]
  let q := gd D ε ⟨x,r,z⟩
  let d := Real.sqrt ε
  have hd : 0 < d := Real.sqrt_pos.mpr he
  have hdn := hd.ne'
  have sq : d^2=ε := Real.sq_sqrt he.le
  let v : R4.Phase := (z,x/d,r/d)
  have old : unpack d v = ⟨x,r,z⟩ := by dsimp [unpack,v]; field_simp
  have raw := gd_unpack D d v
  rw [old,sq] at raw
  let W := scaledStep D d v
  change q=unpack d W at raw
  have a : q.x=d*W.2.1 := congrArg Sliding.Point.x raw
  have b : q.r=d*W.2.2 := congrArg Sliding.Point.r raw
  have c : q.z=W.1 := congrArg Sliding.Point.z raw
  have tx : t*(x/t)=x := by field_simp
  have tr : t*(r/t)=r := by field_simp
  have dx : d*(x/d)=x := by field_simp
  have dr : d*(r/d)=r := by field_simp
  change q.x= -x*mult D (t,p) ∧ q.r=r+N*rRate D (t,p) ∧ q.z=z+N*zRate D (t,p) ∧ nextZ D (t,p)=q.z
  have nb : N ≠ 0 := hn
  dsimp [W,v,scaledStep] at a b c
  simp only [dx,dr] at a b c
  dsimp [p,mult,multRate,rRate,zRate,valleyRate,xyz,xy,nextZ]
  simp only [tx,tr]
  have hs := mean_identity D r z
  rw [a,b,c]
  field_simp [hdn,ht,nb]
  constructor
  all_goals try constructor
  all_goals try constructor
  all_goals ring_nf
  · linarith only [congrArg (x*·) hs]
  all_goals (rw [sq]; ring)

end EoS.R4.Cold

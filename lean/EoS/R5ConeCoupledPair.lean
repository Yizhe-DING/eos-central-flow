module
public import EoS.R5ConeCoupledPolynomial
public import EoS.R5ConeCubicTransfer

/- Goal: corrected physical action pair for the genuinely coupled stable
   example. Progress: explicit pair defect and compact Taylor transfer.
   Next: propagate along the true normalized orbit through a finite horizon. -/
@[expose] public section
noncomputable section
namespace EoS.R5.CoupledPolynomial
open R3.Action R4.Action Set
open scoped ContDiff

def pairError (a C d t : ℝ) (p : Point) : Phase :=
  let q := scaled 0 0 C d t p.1
  let r := -2*a*p.1.1*p.2
  let v := t^3*r
  let s := step a C d t p
  (r*(-(1+t*q.2)-t*C*(2*q.1+v)-t^2*d*(3*q.1^2+3*q.1*v+v^2))-2*a*s.1.1*s.2,
   -t*r*(2*q.1+v)/2)

theorem view_pair (a C d t : ℝ) (p : Point) :
    (step a C d t (step a C d t p)).1 =
      pair 0 0 C d t p.1 + t^3 • pairError a C d t p := by
  let s := step a C d t p
  let q := scaled 0 0 C d t p.1
  let r := -2*a*p.1.1*p.2
  have e : s.1 = q + (t^3*r,0) := view_step ..
  have sx : s.1.1 = q.1+t^3*r := congrArg Prod.fst e
  have su : s.1.2 = q.2 := by simpa using congrArg Prod.snd e
  change (step a C d t s).1 = _
  rw [view_step]
  change scaled 0 0 C d t s.1 + (t^3*(-2*a*s.1.1*s.2),0) =
    scaled 0 0 C d t q + t^3 •
      (r*(-(1+t*q.2)-t*C*(2*q.1+t^3*r)-t^2*d*(3*q.1^2+3*q.1*(t^3*r)+(t^3*r)^2))
        -2*a*s.1.1*s.2, -t*r*(2*q.1+t^3*r)/2)
  ext <;> dsimp only [scaled,Prod.fst_add,Prod.snd_add,Prod.smul_mk,smul_eq_mul] <;> rw [sx,su] <;> ring

private def dom : Set (ℝ × Phase) := {y | y.2.1 ≠ 0}

private theorem smooth_test {R : CircleState → ℝ} (sR : Taylor.Smooth R) (C : ℝ) :
    ContDiffOn ℝ ∞ (fun y : ℝ × Phase => oscArea y.2+y.1*R4.Action.correction R C y.2) dom := by
  exact (smooth_area contDiffOn_snd (fun _ hz => hz)).add
    (contDiffOn_fst.mul (smooth_corr contDiffOn_snd (fun _ hz => hz) sR C))

/-- The measured physical oscillator area has a uniform cubic corrected
    two-step defect on every compact family of prepared inputs x≠0. The
    coefficient uses the eliminated quartic ψ−a²/2. -/
theorem corrected_pair_bound (φ ψ a : ℝ) :
    ∃ R : CircleState → ℝ, Taylor.Smooth R ∧
    ∀ S : Set Point, IsCompact S → (∀ p ∈ S, p.1.1 ≠ 0) →
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t p, 0 ≤ t → t ≤ 1/L → p ∈ S →
      let C := 3*φ
      let d := 4*(ψ-a^2/2)
      let κ := 2*(1+8*(ψ-a^2/2)-18*φ^2)
      let q := (step a C d t (step a C d t p)).1
      let corr := R4.Action.correction R C
      q.1 ≠ 0 ∧ |(oscArea q+t*corr q)-Real.exp (2*κ*t^2)*(oscArea p.1+t*corr p.1)| ≤ L*t^3 := by
  let C := 3*φ
  let ψe := ψ-a^2/2
  let d := 4*ψe
  let κ := 2*(1+8*ψe-18*φ^2)
  obtain ⟨R,sR,transport⟩ := homological 1 0 0 φ ψe 0 one_ne_zero
  let corr := R4.Action.correction R C
  refine ⟨R,sR,?_⟩
  intro S hs nz
  let K := Prod.fst '' S
  have hk : IsCompact K := hs.image continuous_fst
  have nonzero (p : Phase) (hp : p ∈ K) : p.1 ≠ 0 := by obtain ⟨z,hz,rfl⟩ := hp; exact nz z hz
  have inside (p : Phase) (hp : p ∈ K) := domain_zero 0 0 C d p (nonzero p hp)
  obtain ⟨B,hB,base⟩ := compact_flat (domain_open ..) hk inside (defect_smooth 0 0 C d sR) 3
    (fun p hp j hj => defect_flat 0 0 φ ψe sR transport p (nonzero p hp) j hj)
  let g (z : ℝ × Point) := pair 0 0 C d z.1 z.2.1
  let e (z : ℝ × Point) := pairError a C d z.1 z.2
  have sg : ContDiff ℝ ∞ g := by unfold g pair scaled; fun_prop
  have se : ContDiff ℝ ∞ e := by unfold e pairError step increment scaled; fun_prop
  have O : IsOpen dom := isOpen_ne_fun continuous_snd.fst continuous_const
  have mem (p : Point) (hp : p ∈ S) : (0,g (0,p)) ∈ dom := by
    change (pair _ _ _ _ 0 _).1 ≠ 0; rw [pair_zero]; exact nz p hp
  obtain ⟨A,hA,move⟩ := ConeAction.cubic_transfer hs O (smooth_test sR C) sg se mem
  have rate : normalizedRate 0 0 C d = κ := by dsimp [normalizedRate,κ,C,d]; ring
  refine ⟨A+B,by linarith,?_⟩
  intro t p ht htAB hp
  have htA := htAB.trans (one_div_le_one_div_of_le (by linarith : 0 < A) (by linarith))
  have htB := htAB.trans (one_div_le_one_div_of_le (by linarith : 0 < B) (by linarith))
  have mb := move t p ht htA hp
  have old := (base t p.1 ht htB (mem_image_of_mem _ hp)).2
  rw [defect,rate] at old
  let q := (step a C d t (step a C d t p)).1
  have exactp : q = g (t,p)+t^3 • e (t,p) := view_pair ..
  have nq : q.1 ≠ 0 := by rw [exactp]; exact mb.1
  refine ⟨nq,?_⟩
  let J (z : Phase) := oscArea z+t*corr z
  have diff : |J q-J (g (t,p))| ≤ A*t^3 := by rw [exactp]; exact mb.2
  change |J (g (t,p))-Real.exp (2*κ*t^2)*J p.1| ≤ B*t^3 at old
  change |J q-Real.exp (2*κ*t^2)*J p.1| ≤ (A+B)*t^3
  calc
    _ ≤ |J q-J (g (t,p))|+|J (g (t,p))-Real.exp (2*κ*t^2)*J p.1| := abs_sub_le ..
    _ ≤ _ := by rw [add_mul]; exact add_le_add diff old

#print axioms view_pair
#print axioms corrected_pair_bound
end EoS.R5.CoupledPolynomial

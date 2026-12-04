module
public import EoS.R5ConePairFamily

/-! Return from the drift evaluated at corrected slow parameters to the
physical covariant rate at the raw base point. The pair gain changes cubically. -/
@[expose] public section
noncomputable section
namespace EoS.R5.ConeMetric.Coordinates
open R3.Action R4.Action ConeAction.Pair Set Filter
open scoped ContDiff Topology

/-- The two exponential gain factors agree through order two, also after
multiplication by the initial corrected action. This holds uniformly up to
and including zero oscillator action. -/
theorem gain_cubic {G : CircleState → ℝ} (sG : Taylor.Smooth G) {K : Set (State × ℝ)}
    (hk : IsCompact K) (pos : ∀ x∈K, x.1 ∈ positiveStates) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t x, 0 ≤ t → t ≤ 1/C → x∈K →
      let p := x.1
      let i := normalize t x.2 p
      |(Real.exp (2*drift i*t^2)-Real.exp (2*drift p*t^2))*corrected G t i| ≤ C*t^3 := by
  let I (z : ℝ × (State × ℝ)) := normalize z.1 z.2.2 z.2.1
  let U := {z : ℝ × (State × ℝ) | z.2.1 .slope ≠ 0 ∧ I z ∈ positiveStates}
  have iAt (z : ℝ × (State × ℝ)) (nz : z.2.1 .slope ≠ 0) : ContDiffAt ℝ ∞ I z := by
    have ev (j : Slot) : ContDiffAt ℝ ∞ (fun w : ℝ × (State × ℝ) => w.2.1 j) z := by fun_prop
    have u := (ev .momentum).div (ev .slope) nz
    apply contDiffAt_pi.mpr
    intro j
    cases j <;> first | exact ev _ | exact (ev .slope).sub ((contDiffAt_fst.mul u).mul (ev .sharpHess)) | exact (ev .confinement).sub ((contDiffAt_fst.mul u).mul contDiffAt_snd.snd) | exact u.add (((contDiffAt_fst.mul (ev .sharpHess)).mul (u.pow 2)).div (contDiffAt_const.mul (ev .slope)) (mul_ne_zero (by norm_num) nz))
  have op : IsOpen U := isOpen_iff_mem_nhds.mpr fun z hz => by
    have n : z.2.1 .slope ≠ 0 := hz.1
    have p : I z ∈ positiveStates := hz.2
    have cont : Continuous (fun w : ℝ × (State × ℝ) => w.2.1 .slope) := by fun_prop
    have po : IsOpen positiveStates := (isOpen_lt continuous_const (continuous_apply Slot.slope)).inter
      (isOpen_lt continuous_const (continuous_apply Slot.confinement))
    exact Filter.Eventually.and (cont.continuousAt.eventually_ne n) ((iAt z n).continuousAt (po.mem_nhds p))
  have at0 (x : State × ℝ) (hx : x∈K) : (0,x) ∈ U := by
    have h := pos x hx
    exact ⟨h.1.ne',by simpa [I,normalize,positiveStates] using h⟩
  have si : ContDiffOn ℝ ∞ I U := fun z hz => (iAt _ hz.1).contDiffWithinAt
  have ds {p : ℝ × (State × ℝ) → State}
      (sp : ContDiffOn ℝ ∞ p U) (nz : ∀ z∈U, p z .slope ≠ 0) : ContDiffOn ℝ ∞ (fun z => drift (p z)) U := by
    have ev (j : Slot) := contDiffOn_pi.mp sp j
    have sc := (ev .slopeSpeed).div (ev .slope) nz
    unfold drift rate; fun_prop
  have dI := ds si (fun _ hz => hz.2.1.ne')
  have dP := ds (contDiffOn_snd.fst (s:=U)) (fun _ hz => hz.1)
  have sp : ContDiffOn ℝ ∞ (fun z => phase (I z)) U := (contDiffOn_pi.mp si _).prodMk ((contDiffOn_pi.mp si _).prodMk (contDiffOn_pi.mp si _))
  have mem : MapsTo (fun z => phase (I z)) U positiveCylinder := fun _ hz => hz.2.2
  have ar := physical_differentials.1.comp sp mem
  have cor := chi_smooth sG si sp mem
  let J (z : ℝ × (State × ℝ)) := corrected G z.1 (I z)
  have sj : ContDiffOn ℝ ∞ J U := ((contDiffOn_pi.mp si _).mul ar).add (contDiffOn_fst.mul cor)
  let err (z : ℝ × (State × ℝ)) := (Real.exp (2*drift (I z)*z.1^2)-Real.exp (2*drift z.2.1*z.1^2))*J z
  have sm : ContDiffOn ℝ ∞ err U := by dsimp only [err]; fun_prop
  obtain ⟨C,hC,H⟩ := compact_flat op hk at0 sm 3 (by
    intro x hx j hj
    have nh := op.mem_nhds (at0 x hx)
    have st := (dI.contDiffAt nh).comp 0 (contDiffAt_id.prodMk (contDiffAt_const (c:=x)))
    obtain ⟨v,jv⟩ := Jet2.of_smooth st (st.differentiableAt (by simp)).hasDerivAt
    have sc := (sj.contDiffAt nh).comp 0 (contDiffAt_id.prodMk (contDiffAt_const (c:=x)))
    obtain ⟨w,jw⟩ := Jet2.of_smooth sc (sc.differentiableAt (by simp)).hasDerivAt
    have law := (((((Jet2.const 2).mul jv).mul Jet2.time.sq).exp).sub
      (((Jet2.const (2*drift x.1)).mul Jet2.time.sq).exp)).mul jw
    have rate0 : drift (I (0,x))=drift x.1 := by simp [I,normalize,drift]
    have flat : Jet2 (fun t => err (t,x)) 0 0 0 := by
      convert law using 1 <;> first | rfl | simp [Function.comp_def,rate0]
    interval_cases j
    · exact flat.val0
    · exact (timeJet_deriv op sm 0 0 x (at0 x hx)).unique flat.first
    · have near : (fun t => timeJet 1 err (t,x)) =ᶠ[𝓝 0] deriv (fun t => err (t,x)) := by
        filter_upwards [(continuous_id.prodMk (continuous_const (y:=x))).continuousAt nh] with t ht
        exact (timeJet_deriv op sm 0 t x ht).deriv.symm
      exact ((timeJet_deriv op sm 1 0 x (at0 x hx)).congr_of_eventuallyEq near.symm).unique flat.second)
  exact ⟨C,hC,fun t x ht hc hx => (H t x ht hc hx).2⟩

#print axioms gain_cubic
end EoS.R5.ConeMetric.Coordinates

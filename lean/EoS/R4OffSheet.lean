module

public import EoS.R4OffSheetStatement
public import EoS.R4Drift

@[expose] public section
noncomputable section
namespace EoS.R4
open Set R3.Action
open scoped ContDiff

private theorem sheetB (D : Data) (z : ℝ) :
    offB D (0,z)= -slope D z*normalH D z := by
  simp [offB,s_pz_zero,slope_pr,h_pr]
private theorem sheetD (D : Data) (z : ℝ) :
    offD D (0,z)=(slope D z)^2 := by simp [offD,slope_pr,s_pz_zero]

theorem off_initial (D : Data) (ε x z : ℝ) :
    offPhysical D ε ⟨x,0,z⟩=physical D ε ⟨x,0,z⟩ := by
  simp [offPhysical,physical,sheetB,sheetD]

private abbrev Input := ℝ × Phase
private def valley (w : Input) : Plane := (w.1*w.2.2.2,w.2.1)
private def B (D : Data) (w : Input) := offB D (valley w)
private def G (D : Data) (w : Input) := offD D (valley w)
private def vel (D : Data) (w : Input) := meanSlope D (valley w)*w.2.2.2
private def reg (D : Data) := {w : Input | w.2 ∈ omega D ∧ 0<B D w ∧ 0<G D w}
private def raw (D : Data) (w : Input) :=
  area (B D w) (G D w) ((vel D w)^2/2 + V (B D w) (G D w) (Real.log w.2.2.1))

private theorem bSmooth (D : Data) : ContDiff ℝ ∞ (B D) := by
  have ps := pr_smooth D.smoothS
  have ph := pr_smooth D.smoothH
  have zs := pz_smooth D.smoothS
  have zh := pz_smooth D.smoothH
  unfold B offB valley; fun_prop

private theorem dSmooth (D : Data) : ContDiff ℝ ∞ (G D) := by
  have ps := pr_smooth D.smoothS
  have zs := pz_smooth D.smoothS
  unfold G offD valley; fun_prop

private theorem regOpen (D : Data) : IsOpen (reg D) :=
  ((omega_open D).preimage continuous_snd).inter
    ((isOpen_lt continuous_const (bSmooth D).continuous).inter
      (isOpen_lt continuous_const (dSmooth D).continuous))

private theorem rawSmooth (D : Data) : ContDiffOn ℝ ∞ (raw D) (reg D) := by
  let S := reg D
  have bs := (bSmooth D).contDiffOn (s:=S)
  have gs := (dSmooth D).contDiffOn (s:=S)
  have sq := bs.sqrt (fun _ hw => ne_of_gt hw.2.1)
  have cs : ContDiffOn ℝ ∞ (fun w => center (B D w) (G D w)) S := by
    unfold R3.Action.center
    exact (((contDiffOn_const.mul bs).div gs (fun _ hw => hw.2.2.ne')).log
      (fun _ hw => (div_pos (mul_pos (by norm_num) hw.2.1) hw.2.2).ne')).div_const 2
  have ls : ContDiffOn ℝ ∞ (fun w : Input => Real.log w.2.2.1) S :=
    contDiffOn_snd.snd.fst.log (fun _ hw => hw.1.2)
  have vs : ContDiff ℝ ∞ (vel D) := by
    have ms := mean_smooth D
    unfold vel valley; fun_prop
  let l (w : Input) := Real.log w.2.2.1-center (B D w) (G D w)+center 1 1
  let v (w : Input) := vel D w/Real.sqrt (B D w)
  have sm : ContDiffOn ℝ ∞ (fun w : Input => ((1:ℝ),l w,v w)) S :=
    contDiffOn_const.prodMk (((ls.sub cs).add contDiffOn_const).prodMk
      (vs.contDiffOn.div sq (fun _ hw => (Real.sqrt_pos.mpr hw.2.1).ne')))
  have j := physical_differentials.1.comp sm (fun _ _ => (show (0:ℝ)<1 from zero_lt_one))
  exact (sq.mul j).congr (fun w hw => area_universal hw.2.1 hw.2.2 _ _)

private theorem regZero (D : Data) {p : Phase} (hp : p∈omega D) : ((0:ℝ),p) ∈ reg D := by
  have ha := slope_pos D p.1
  have hn : 0 < -normalH D p.1 := (div_pos_iff_of_pos_right ha).mp hp.1
  exact ⟨hp,by simpa [B,valley,sheetB] using mul_pos ha hn,
    by simpa [G,valley,sheetD] using sq_pos_of_pos ha⟩

private theorem rawZero (D : Data) (p : Phase) (hp : p∈omega D) :
    raw D (0,p)=measured D 0 p := by
  have b : -slope D p.1*normalH D p.1=(slope D p.1)^2*beta D p.1 := by
    unfold beta; field_simp
  simp only [raw,B,G,valley,vel,zero_mul,mean_sheet,sheetB,sheetD,b,
    area_normalize (slope_pos D p.1) hp.1,measured]
    
private theorem rawEq (D : Data) (t : ℝ) (ht : 0<t) (p : Phase) :
    offPhysical D (t^2) (unpack t p)=raw D (t,p) := by
  simp only [offPhysical,unpack,Real.sqrt_sq ht.le,abs_mul,abs_of_pos ht,
    mul_div_cancel_left₀ _ ht.ne',Real.log_abs,raw,B,G,valley,vel]
  rw [←mean_identity]
  congr 2
  field_simp

private theorem compactOff (D : Data) {K : Set Phase} (hc : IsCompact K) (sub : K ⊆ omega D) :
    ∃ L : ℝ, 1≤L ∧ ∀ t p, 0≤t → t≤1/L → p∈K →
      ((t,p)∈reg D ∧ |raw D (t,p)-measured D t p|≤L*t) := by
  have s := (rawSmooth D).sub ((measured_smooth D).mono (fun _ hw => hw.1 : reg D ⊆ _))
  obtain ⟨L,hL,h⟩ := Action.compact_flat (regOpen D) hc (fun _ hp => regZero D (sub hp)) s 1 (by
    intro p hp j hj
    obtain rfl : j=0 := by omega
    exact sub_eq_zero.mpr (rawZero D p (sub hp)))
  exact ⟨L,hL,fun t p ht cap mem => by simpa using h t p ht cap mem⟩

theorem off_sheet_drift : OffSheetStatement := by
  intro D T Y hT sol M hM
  obtain ⟨C,μ,hC,hμ,law⟩ := nonzero_rate_of_compactJet compact_jet D T Y hT sol M hM
  obtain ⟨ρ,hρ,K,hK,sub,tube⟩ := compact_tube D T Y hT sol M hM
  obtain ⟨L,hL,compare⟩ := compactOff D hK sub
  have lp : 0<L := by linarith
  let d := min (ρ/C) (1/L)
  have dp : 0<d := lt_min (div_pos hρ hC) (by positivity)
  refine ⟨L+C,min μ (d^2),by linarith,lt_min hμ (sq_pos_of_pos dp),?_⟩
  intro ε E x he he' hE hem hx k hk
  let t := Real.sqrt ε
  let q := orbit D ε x (Y 0) k
  let p := pack t q
  have tp : 0<t := Real.sqrt_pos.mpr he
  have sq : t^2=ε := Real.sq_sqrt he.le
  have cap : t≤d := Real.sqrt_le_iff.mpr ⟨dp.le,he'.trans (min_le_right _ _)⟩
  obtain ⟨nz,law'⟩ := law ε E x he (he'.trans (min_le_left _ _)) hE hem hx k hk
  change |q.r|+max |q.z-Y ((k:ℝ)*ε)| |physical D ε q-physical D ε ⟨x,0,Y 0⟩*factor D Y ((k:ℝ)*ε)|≤C*t at law'
  have guard : |q.r|+‖obs D (t^2) q-refPath D Y E ((k:ℝ)*ε)‖≤ρ := by
    rw [sq]
    change |q.r|+max _ |physical D ε q-physical D 1 ⟨Real.exp (-E),0,Y 0⟩*factor D Y ((k:ℝ)*ε)|≤ρ
    rw [←initial_area he hx]
    have m := (le_div_iff₀ hC).mp (cap.trans (min_le_left _ _))
    exact law'.trans (by linarith only [m])
  have pk : p ∈ K := tube t E ((k:ℝ)*ε) q tp ⟨hE,hem⟩ ⟨by positivity,hk⟩ nz guard
  obtain ⟨safe,gap⟩ := compare t p tp.le (cap.trans (min_le_right _ _)) pk
  have unp : unpack t p=q := by
    change unpack t (pack t q)=q
    obtain ⟨xx,rr,zz⟩ := q
    simp only [pack,unpack,Sliding.Point.mk.injEq,and_true]
    constructor <;> field_simp [tp.ne']
  have val : valley (t,p)=(q.r,q.z) := Prod.ext (congrArg Sliding.Point.r unp) rfl
  have b : 0<offB D (q.r,q.z) := by simpa only [B,val] using safe.2.1
  have g : 0<offD D (q.r,q.z) := by simpa only [G,val] using safe.2.2
  rw [←rawEq D t tp p,←measured_eq D t tp p (sub pk).1,unp,sq] at gap
  have core : |physical D ε q-physical D ε ⟨x,0,Y 0⟩*factor D Y ((k:ℝ)*ε)| ≤ C*t := by
    linarith only [law',abs_nonneg q.r,le_max_right |q.z-Y ((k:ℝ)*ε)|
      |physical D ε q-physical D ε ⟨x,0,Y 0⟩*factor D Y ((k:ℝ)*ε)|]
  refine ⟨b,g,max_le ?_ ?_⟩
  · exact gap.trans (mul_le_mul_of_nonneg_right (by linarith) tp.le)
  · rw [off_initial]
    have triangle := abs_sub_le (offPhysical D ε q) (physical D ε q)
      (physical D ε ⟨x,0,Y 0⟩*factor D Y ((k:ℝ)*ε))
    linarith only [triangle,gap,core]

example : type_of% off_sheet_drift = OffSheetStatement := rfl
#print axioms off_sheet_drift

end EoS.R4

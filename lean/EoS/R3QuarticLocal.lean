module

public import EoS.R3QuarticLog
public import EoS.R3QuarticTransport
public import EoS.R3QuarticEstimate

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open Set
open scoped ContDiff
open Taylor

theorem quartic_local : QuarticLocalStatement := by
  intro ψ hψ
  let c := 4*ψ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  obtain ⟨R,sR,ss,dR⟩ := quartic_transport c
  obtain ⟨sF,sh,sP,_,eqs⟩ := physical_differentials
  let negSrc (p : CircleState) := -quarticSource c p
  have sn : Smooth negSrc := ss.neg
  have dr : ∀ p ∈ positiveCylinder, fderiv ℝ R p (phaseField p) = -negSrc p := by
    intro p hp; simpa [negSrc] using dR p hp
  let corr (p : CircleState) := weight Hphase p+R p
  have scorr : Smooth corr := (weight_smooth sh).add sR
  refine ⟨fun b l u => corr (b,l,u),?_⟩
  intro B hB
  have bpos : 0 < B := by linarith
  obtain ⟨J,hJ,ej⟩ := quartic_log_jet ψ hψ B hB
  let Q := Real.exp (2*B)
  have Qp : 0 ≤ Q := (Real.exp_pos _).le
  let cap := 4+B+B^2+J+c*Q+B*Q
  have bas : B+B^2+J+c*Q ≤ cap := by dsimp [cap]; linarith [mul_nonneg bpos.le Qp]
  have cq := mul_nonneg hc Qp
  have cB : B ≤ cap := by linarith [sq_nonneg B]
  have cW : 1+B ≤ cap := by linarith [sq_nonneg B]
  have cV : B*Q ≤ cap := by dsimp [cap]; linarith [sq_nonneg B]
  have c1 : 1 ≤ cap := hB.trans cB
  obtain ⟨Lf,hLf,ef⟩ := flat_bound (fsmooth sF sh sP) 3 cap c1 (fflat sF sh sP (fun p hp => (eqs p hp).1))
  obtain ⟨Lr,hLr,er⟩ := flat_bound (csmooth sR sn) 2 cap c1 (cflat sR sn dr)
  obtain ⟨Ls,hLs,es⟩ := flat_bound (dsmooth sh) 2 cap c1 (dflat sh (fun p hp => (eqs p hp).2.1))
  let box : Set CircleState := Icc ((1/2:ℝ),-B,-B) (B,B,B)
  let major (p : CircleState) := |corr p|+|Hphase p|+|drive p.1 p.2.1|+|Pphase p|+|phaseArea p|
  have sub : box ⊆ positiveCylinder := by
    intro p hp
    have low : (1/2:ℝ) ≤ p.1 := hp.1.1
    change 0<p.1
    linarith
  have df : Continuous (fun p : CircleState => drive p.1 p.2.1) := by unfold drive; fun_prop
  have majc : ContinuousOn major box :=
    ((((scorr.continuousOn.abs.add sh.continuousOn.abs).add df.continuousOn.abs).add sP.continuousOn.abs).add sF.continuousOn.abs).mono sub
  obtain ⟨W,hW⟩ := (isCompact_Icc : IsCompact box).bddAbove_image majc
  let L := max (max Lf Lr) (max Ls (max W (J+B+4*c*B+2)))
  have fL : Lf ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have rL : Lr ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have sL : Ls ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have wL : W ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have bL : J+B+4*c*B+2 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have cBp : 0 ≤ 4*c*B := by positivity
  have jL : J ≤ L := by linarith
  have hL : 0<L := by linarith
  let N := 3*L+3*L^2+2*L^3
  have LN : L ≤ N := by dsimp [N]; linarith [sq_nonneg L,pow_nonneg hL.le 3]
  refine ⟨N,by linarith,?_⟩
  intro b l u hbp hb hl hu
  have zz : (b,l,u) ∈ box := ⟨⟨hbp,(abs_le.mp hl).1,(abs_le.mp hu).1⟩,
    ⟨(abs_le.mp hb).2,(abs_le.mp hl).2,(abs_le.mp hu).2⟩⟩
  have maj := (hW (Set.mem_image_of_mem major zz)).trans wL
  dsimp only [major] at maj
  have abs1 := abs_nonneg (corr (b,l,u))
  have abs2 := abs_nonneg (Hphase (b,l,u))
  have abs3 := abs_nonneg (drive b l)
  have abs4 := abs_nonneg (Pphase (b,l,u))
  have abs5 := abs_nonneg (phaseArea (b,l,u))
  refine ⟨by linarith,show |phaseArea (b,l,u)| ≤ N by linarith,?_⟩
  intro t ht htN
  have htL := htN.trans (one_div_le_one_div_of_le hL LN)
  have small := (le_div_iff₀ hL).mp htL
  have ht1 : t ≤ 1 := by nlinarith only [small,mul_nonneg ht.le (by linarith : 0 ≤ L-1)]
  obtain ⟨j,lj,jerr⟩ := ej l u t hl hu ht (htL.trans (one_div_le_one_div_of_le (by linarith) jL))
  let q := Real.exp (2*l)
  let v := -u*q
  let w := 1+t*u
  let p : Tests := ![b,l,u,1,w,j,v]
  have qq : q ≤ Q := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hl).2])
  have qp : 0 ≤ q := (Real.exp_pos _).le
  have bv : |v| ≤ cap := by
    dsimp [v]; rw [abs_mul,abs_neg,abs_of_nonneg qp]; exact (mul_le_mul hu qq qp bpos.le).trans cV
  have twu : |t*u| ≤ B := by rw [abs_mul,abs_of_pos ht]; simpa using mul_le_mul ht1 hu (abs_nonneg _) zero_le_one
  have bw : |w| ≤ cap := by
    have hz := abs_add_le (1:ℝ) (t*u)
    rw [abs_one] at hz
    dsimp [w]; linarith
  have bj : |j| ≤ cap := by
    have mid : 0 ≤ u^2/2+c*q := by positivity
    have hz := abs_sub_le j (u^2/2+c*q) 0
    rw [sub_zero,sub_zero,abs_of_nonneg mid] at hz
    have u2 := sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2
    change |j-(u^2/2+c*q)| ≤ J*t at jerr
    nlinarith only [bas,hz,jerr,u2,mul_nonneg (by linarith : 0 ≤ J) (sub_nonneg.mpr ht1),
      mul_le_mul_of_nonneg_left qq hc,sq_nonneg B,bpos.le]
  have pb (i : Fin 7) : |p i| ≤ cap := by
    fin_cases i
    · exact hb.trans cB
    · exact hl.trans cB
    · exact hu.trans cB
    · simpa [p] using c1
    · exact bw
    · exact bj
    · exact bv
  have hp0 : 1/2 ≤ p 0 := hbp
  have Fjet := ef t p ht (htL.trans (one_div_le_one_div_of_le (by linarith) fL)) hp0 pb
  have Rjet := er t p ht (htL.trans (one_div_le_one_div_of_le (by linarith) rL)) hp0 pb
  have Sjet := es t p ht (htL.trans (one_div_le_one_div_of_le (by linarith) sL)) hp0 pb
  have nextpt : path t p = (b+t^2*w,quarticFastL ψ t l u,fastP 0 b t l u) := by
    change (b+t^2*w,l+t*1*u+t^2*j,u+t*1*drive b l+t^2*v) = _
    rw [lj]; dsimp [fastP,drive,v,q]; congr 1; congr 1 <;> ring
  have Fjet' := Fjet.trans (mul_le_mul_of_nonneg_right fL (pow_nonneg ht.le 3))
  have Rjet' := Rjet.trans (mul_le_mul_of_nonneg_right rL (sq_nonneg t))
  have Sjet' := Sjet.trans (mul_le_mul_of_nonneg_right sL (sq_nonneg t))
  dsimp only [fdef,cdef,ddef] at Fjet' Rjet' Sjet'
  have initialp : initial p = (b,l,u) := rfl
  rw [initialp,nextpt] at Fjet' Rjet' Sjet'
  have hg : 0 ≤ 4*c*b := mul_nonneg (by positivity) (by linarith)
  have gL : 4*c*b ≤ L := by linarith [mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (by positivity : 0 ≤ 4*c)]
  have hw : |w-1| ≤ L*t := by
    dsimp [w]; rw [add_sub_cancel_left,abs_mul,abs_of_pos ht]
    nlinarith only [mul_le_mul_of_nonneg_left (hu.trans (by linarith : B ≤ L)) ht.le]
  have expo : 16*ψ*b*t^2 = 4*c*b*t^2 := by dsimp [c]; ring
  dsimp only
  rw [expo]
  apply quartic_combine (h:=Hphase (b,l,u)) (P:=Pphase (b,l,u)) (f:=drive b l) (q:=q) (j:=j) (w:=w)
    ht ht1 (by linarith) hg gL small (jerr.trans (mul_le_mul_of_nonneg_right jL ht.le)) hw
    (by linarith) (by linarith) (by linarith) (show |phaseArea (b,l,u)| ≤ L by linarith)
    (show |corr (b,l,u)| ≤ L by linarith)
  · change |_-_-t^2*(w*Pphase (b,l,u)+Hphase (b,l,u)*
      (-drive b l*j+u*v+1^2*(q*u^2+(drive b l)^2)/2))| ≤ _ at Fjet'
    simpa only [phaseArea,one_pow,one_mul,v] using Fjet'
  · change |_-_+t*1*(-quarticSource c (b,l,u))| ≤ _ at Rjet'
    simpa only [mul_one,mul_neg,←sub_eq_add_neg,quarticSource,phaseArea] using Rjet'
  · change |_-_-t*1*Hphase (b,l,u)*flowK b l u| ≤ _ at Sjet'
    simpa only [mul_one,flowK,mul_div_assoc,q] using Sjet'

example : type_of% quartic_local = QuarticLocalStatement := rfl
#print axioms quartic_local

end EoS.R3.Action

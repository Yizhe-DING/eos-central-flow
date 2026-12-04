module

public import EoS.R3ConfLocalStatement
public import EoS.R3AreaDifferential
public import EoS.R3TaylorJets
public import EoS.R3TrackingLocal

@[expose] public section
noncomputable section
namespace EoS.R3.Action

open Set
open scoped ContDiff
open Taylor

private theorem conf_combine {F F' S S' D D' h f q u j t L B : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (ht2 : 2*t^2 ≤ 1) (hL : 0 ≤ L)
    (hj : |j-u^2/2| ≤ B*t) (hh : |h| ≤ L) (hf : |f| ≤ L)
    (hv : |F| ≤ L) (hc : |S+D| ≤ L)
    (ef : |F'-F-t^2*(h*(-f*j+u*(u*(2-q))+(q*u^2+f^2)/2))| ≤ L*t^3)
    (ed : |D'-D-t*2*(F-h*u^2)| ≤ L*t^2)
    (es : |S'-S-t*h*((q+f)*u^2-f^2)/2| ≤ L*t^2) :
    |(F'+t*(S'+D'))-Real.exp (2*t^2)*(F+t*(S+D))| ≤ (13*L+B*L^2)*t^3 := by
  let e1 := F'-F-t^2*(h*(-f*j+u*(u*(2-q))+(q*u^2+f^2)/2))
  let e2 := D'-D-t*2*(F-h*u^2)
  let e3 := S'-S-t*h*((q+f)*u^2-f^2)/2
  let d := Real.exp (2*t^2)-1-2*t^2
  have pos : 0 ≤ 2*t^2 := by positivity
  have bd0 := Real.abs_exp_sub_one_sub_id_le (x:=2*t^2) (by rwa [abs_of_nonneg pos])
  have bd : |d| ≤ 4*t^4 := by dsimp [d]; nlinarith only [bd0]
  have low := Real.add_one_le_exp (2*t^2)
  have bd1 : |Real.exp (2*t^2)-1| ≤ 6*t^2 := by
    rw [abs_of_nonneg (by linarith)]
    have ts := mul_self_le_mul_self ht.le ht1
    nlinarith only [(abs_le.mp bd0).2, ts, mul_nonneg (sq_nonneg t)
      (by nlinarith only [ts] : 0 ≤ 1-t^2)]
  have split : (F'+t*(S'+D'))-Real.exp (2*t^2)*(F+t*(S+D)) =
      e1+t*e2+t*e3-t^2*(j-u^2/2)*h*f-d*F-(Real.exp (2*t^2)-1)*t*(S+D) := by
    dsimp [e1,e2,e3,d]; ring
  have Bt : 0 ≤ B*t := (abs_nonneg _).trans hj
  have bt : 0 ≤ B := (nonneg_of_mul_nonneg_left Bt ht)
  rw [split]
  calc
    _ ≤ |e1|+t*|e2|+t*|e3|+t^2*|j-u^2/2| * |h| * |f|+|d| * |F|+
        |Real.exp (2*t^2)-1| * t*|S+D| := by
        grw [abs_sub,abs_sub,abs_sub,abs_add_le,abs_add_le]
        simp only [abs_mul,abs_pow,abs_of_pos ht,le_refl]
    _ ≤ L*t^3+t*(L*t^2)+t*(L*t^2)+t^2*(B*t)*L*L+(4*t^4)*L+(6*t^2)*t*L := by
        gcongr
    _ ≤ _ := by
      have rem := mul_nonneg (mul_nonneg (pow_nonneg ht.le 3) hL) (sub_nonneg.mpr ht1)
      nlinarith only [rem]

private theorem log_jet {l u t B : ℝ} (ht : 0 < t) (htB : t*B ≤ 1) (hu : |u| ≤ B) :
    ∃ j : ℝ, fastL t l u = l+t*u+t^2*j ∧ |j-u^2/2| ≤ (4*B^3)*t := by
  let j := (Real.log (1+t*u+(t*u)^2)-t*u)/t^2
  have tw : |t*u| ≤ 1 := by rw [abs_mul,abs_of_pos ht]; exact (mul_le_mul_of_nonneg_left hu ht.le).trans htB
  have logr := log_quadratic_remainder tw
  rw [abs_mul,abs_of_pos ht] at logr
  refine ⟨j,?_,?_⟩
  · dsimp [fastL,j]; field_simp; ring
  · have eq : j-u^2/2=(Real.log (1+t*u+(t*u)^2)-t*u-(t*u)^2/2)/t^2 := by
      dsimp [j]; field_simp
    rw [eq,abs_div,abs_of_nonneg (sq_nonneg t),div_le_iff₀ (sq_pos_of_pos ht)]
    have up := pow_le_pow_left₀ (abs_nonneg u) hu 3
    nlinarith only [logr,mul_le_mul_of_nonneg_right up (pow_nonneg ht.le 3)]

theorem confinement_local : ConfLocalStatement := by
  obtain ⟨D,sD,eqD⟩ := confinement_homological
  obtain ⟨sF,sh,sP,_,eqs⟩ := physical_differentials
  let src (p : CircleState) := -2*(phaseArea p-Hphase p*p.2.2^2)
  have ss : Smooth src := by
    exact contDiffOn_const.mul (sF.sub (sh.mul (by fun_prop)))
  have dh : ∀ p ∈ positiveCylinder, fderiv ℝ D p (phaseField p) = -src p := by
    intro p hp; rw [eqD p hp]; dsimp [src]; ring
  let corr (l u : ℝ) := weight Hphase (1,l,u)+D (1,l,u)
  refine ⟨corr,?_⟩
  intro B hB
  let B₀ := 4*B^3
  let cap := 4+B+B^2+B₀+B*(2+Real.exp (2*B))
  have bpos : 0 < B := by linarith
  have bp : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have base : B+B^2+B₀ ≤ cap := by dsimp [cap]; linarith [mul_nonneg bpos.le (by positivity : 0 ≤ 2+Real.exp (2*B))]
  have cB : B ≤ cap := by linarith [sq_nonneg B]
  have boundv : B*(2+Real.exp (2*B)) ≤ cap := by dsimp [cap]; linarith [sq_nonneg B]
  have c1 : 1 ≤ cap := by linarith
  obtain ⟨Lf,hLf,ef⟩ := flat_bound (fsmooth sF sh sP) 3 cap c1 (fflat sF sh sP (fun p hp => (eqs p hp).1))
  obtain ⟨Ld,hLd,ed⟩ := flat_bound (csmooth sD ss) 2 cap c1 (cflat sD ss dh)
  obtain ⟨Ls,hLs,es⟩ := flat_bound (dsmooth sh) 2 cap c1 (dflat sh (fun p hp => (eqs p hp).2.1))
  let box : Set (ℝ × ℝ) := Icc (-B,-B) (B,B)
  let major (z : ℝ × ℝ) :=
    |corr z.1 z.2|+|Hphase (1,z.1,z.2)|+|drive 1 z.1|+|envF 1 z.1 z.2|
  have emb : Continuous (fun z : ℝ × ℝ => ((1:ℝ),z)) := continuous_const.prodMk continuous_id
  have gd (g : CircleState → ℝ) (sg : Smooth g) : Continuous (fun z : ℝ × ℝ => g (1,z)) :=
    sg.continuousOn.comp_continuous emb (fun _ => show (0:ℝ)<1 by norm_num)
  have mc : Continuous major := by
    apply Continuous.add
    · exact (((gd (weight Hphase) (weight_smooth sh)).add (gd D sD)).abs.add (gd Hphase sh).abs).add
        (by unfold drive; fun_prop)
    · exact (gd phaseArea sF).abs
  obtain ⟨W,hW⟩ := (isCompact_Icc : IsCompact box).bddAbove_image mc.continuousOn
  let L := max (max Lf Ld) (max Ls (max W (B+2)))
  have fL : Lf ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have dL : Ld ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have sL : Ls ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have wL : W ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have bL : B+2 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hL : 0 < L := by linarith
  let N := 13*L+B₀*L^2
  have LN : L ≤ N := by dsimp [N]; linarith [mul_nonneg bp (sq_nonneg L)]
  refine ⟨N,by linarith,?_⟩
  intro l u hl hu
  have zz : (l,u) ∈ box := ⟨⟨(abs_le.mp hl).1,(abs_le.mp hu).1⟩,⟨(abs_le.mp hl).2,(abs_le.mp hu).2⟩⟩
  have maj := (hW (Set.mem_image_of_mem major zz)).trans wL
  dsimp only [major] at maj
  have ab1 := abs_nonneg (corr l u)
  have ab2 := abs_nonneg (Hphase (1,l,u))
  have ab3 := abs_nonneg (drive 1 l)
  have ab4 := abs_nonneg (envF 1 l u)
  refine ⟨by linarith,by linarith,?_⟩
  intro t ht htN
  have htL := htN.trans (one_div_le_one_div_of_le hL LN)
  have small := (le_div_iff₀ hL).mp htL
  have htB : t*B ≤ 1 := by nlinarith only [small,mul_nonneg ht.le (by linarith : 0 ≤ L-B)]
  have ht1 : t ≤ 1 := by nlinarith only [htB,mul_nonneg ht.le (sub_nonneg.mpr hB)]
  have ht2 : 2*t^2 ≤ 1 := by
    nlinarith only [small,mul_nonneg ht.le (by linarith : 0 ≤ L-2),mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  obtain ⟨j,lj,jerr⟩ := log_jet (l:=l) ht htB hu
  let q := Real.exp (2*l)
  let v := u*(2-q)
  let p : Tests := ![1,l,u,1,0,j,v]
  have qq : q ≤ Real.exp (2*B) := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hl).2])
  have bv : |v| ≤ cap := by
    dsimp [v]
    rw [abs_mul]
    have hq : |2-q| ≤ 2+Real.exp (2*B) := by
      have hh := abs_sub (2:ℝ) q
      rw [abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_pos (Real.exp_pos _)] at hh
      linarith
    exact (mul_le_mul hu hq (abs_nonneg _) bpos.le).trans boundv
  have bj : |j| ≤ cap := by
    have hh := abs_sub_le j (u^2/2) 0
    rw [sub_zero,sub_zero,abs_of_nonneg (by positivity : 0 ≤ u^2/2)] at hh
    have u2 := sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2
    nlinarith only [base,hh,jerr,u2,mul_nonneg bp (sub_nonneg.mpr ht1),sq_nonneg B,bpos.le]
  have pb (i : Fin 7) : |p i| ≤ cap := by
    fin_cases i
    · simpa [p] using c1
    · exact hl.trans cB
    · exact hu.trans cB
    · simpa [p] using c1
    · simpa [p] using (le_trans (by norm_num : (0:ℝ)≤1) c1)
    · exact bj
    · exact bv
  have hp0 : 1/2 ≤ p 0 := by norm_num [p]
  have Fjet := ef t p ht (htL.trans (one_div_le_one_div_of_le (by linarith) fL)) hp0 pb
  have Djet := ed t p ht (htL.trans (one_div_le_one_div_of_le (by linarith) dL)) hp0 pb
  have Sjet := es t p ht (htL.trans (one_div_le_one_div_of_le (by linarith) sL)) hp0 pb
  have nextpt : path t p = (1,fastL t l u,fastP 1 1 t l u) := by
    change (1+t^2*0,l+t*1*u+t^2*j,u+t*1*drive 1 l+t^2*v) = _
    rw [lj]; dsimp [fastP,drive,v,q]; congr 1 <;> congr 1 <;> ring
  have Fjet' := Fjet.trans (mul_le_mul_of_nonneg_right fL (pow_nonneg ht.le 3))
  have Djet' := Djet.trans (mul_le_mul_of_nonneg_right dL (sq_nonneg t))
  have Sjet' := Sjet.trans (mul_le_mul_of_nonneg_right sL (sq_nonneg t))
  dsimp only [fdef,cdef,ddef] at Fjet' Djet' Sjet'
  have initialp : initial p = (1,l,u) := rfl
  rw [initialp] at Fjet' Djet' Sjet'
  rw [nextpt] at Fjet' Djet' Sjet'
  apply conf_combine (h:=Hphase (1,l,u)) (f:=drive 1 l) (q:=q) (j:=j) ht ht1 ht2 hL.le jerr
    (by linarith) (by linarith) (by linarith) (show |corr l u| ≤ L by linarith)
  · change |_-_-t^2*(0*Pphase (1,l,u)+Hphase (1,l,u)*
      (-drive 1 l*j+u*v+1^2*(q*u^2+(drive 1 l)^2)/2))| ≤ _ at Fjet'
    simpa only [phaseArea,zero_mul,zero_add,one_pow,one_mul,v] using Fjet'
  · change |_-_+t*1*(-2*(envF 1 l u-Hphase (1,l,u)*u^2))| ≤ _ at Djet'
    simpa only [mul_one,mul_neg,neg_mul,←mul_assoc, ←sub_eq_add_neg] using Djet'
  · change |_-_-t*1*Hphase (1,l,u)*flowK 1 l u| ≤ _ at Sjet'
    simpa only [mul_one,flowK,mul_div_assoc,q] using Sjet'

example : type_of% confinement_local = ConfLocalStatement := rfl
#print axioms confinement_local

end EoS.R3.Action

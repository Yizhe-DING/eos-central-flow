module

public import EoS.R3QuarticStatement
public import EoS.R3TrackingLocal

@[expose] public section
noncomputable section
namespace EoS.R3.Action

theorem quartic_combine {F F' S S' R R' h P f q u j w b c t L : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hL : 1 ≤ L) (hg : 0 ≤ 4*c*b) (gL : 4*c*b ≤ L)
    (htL : t*L ≤ 1) (hj : |j-(u^2/2+c*q)| ≤ L*t) (hw : |w-1| ≤ L*t)
    (hh : |h| ≤ L) (hf : |f| ≤ L) (hP : |P| ≤ L) (hv : |F| ≤ L) (hc : |S+R| ≤ L)
    (ef : |F'-F-t^2*(w*P+h*(-f*j+u*(-u*q)+(q*u^2+f^2)/2))| ≤ L*t^3)
    (er : |R'-R-t*(-P+c*(h*f*q+4*b*F))| ≤ L*t^2)
    (es : |S'-S-t*h*((q+f)*u^2-f^2)/2| ≤ L*t^2) :
    |(F'+t*(S'+R'))-Real.exp (4*c*b*t^2)*(F+t*(S+R))| ≤ (3*L+3*L^2+2*L^3)*t^3 := by
  let g := 4*c*b
  let e1 := F'-F-t^2*(w*P+h*(-f*j+u*(-u*q)+(q*u^2+f^2)/2))
  let e2 := R'-R-t*(-P+c*(h*f*q+4*b*F))
  let e3 := S'-S-t*h*((q+f)*u^2-f^2)/2
  let d := Real.exp (g*t^2)-1-g*t^2
  have hL0 : 0 ≤ L := by linarith
  have hs : 0 ≤ g*t^2 := mul_nonneg hg (sq_nonneg _)
  have tl : L*t^2 ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_right htL ht.le,ht1]
  have sg : g*t^2 ≤ L*t^2 := mul_le_mul_of_nonneg_right gL (sq_nonneg _)
  have s1 := sg.trans tl
  have b0 := Real.abs_exp_sub_one_sub_id_le (x:=g*t^2) (by rwa [abs_of_nonneg hs])
  have bd : |d| ≤ L^2*t^4 := by
    have H := pow_le_pow_left₀ hs sg 2
    nlinarith only [b0,H]
  have exlo := Real.add_one_le_exp (g*t^2)
  have bd1 : |Real.exp (g*t^2)-1| ≤ 2*L*t^2 := by
    rw [abs_of_nonneg (by linarith)]
    nlinarith only [(abs_le.mp b0).2, mul_nonneg hs (sub_nonneg.mpr s1),sg]
  have split : (F'+t*(S'+R'))-Real.exp (4*c*b*t^2)*(F+t*(S+R)) =
      e1+t*e2+t*e3+t^2*(w-1)*P-t^2*(j-(u^2/2+c*q))*h*f-d*F-(Real.exp (g*t^2)-1)*t*(S+R) := by
    dsimp [e1,e2,e3,d,g]; ring
  rw [split]
  calc
    _ ≤ |e1|+t*|e2|+t*|e3|+t^2*|w-1| * |P|+t^2*|j-(u^2/2+c*q)| * |h| * |f|+
        |d| * |F|+|Real.exp (g*t^2)-1| * t*|S+R| := by
      grw [abs_sub,abs_sub,abs_sub,abs_add_le,abs_add_le,abs_add_le]
      simp only [abs_mul,abs_pow,abs_of_pos ht,le_refl]
    _ ≤ L*t^3+t*(L*t^2)+t*(L*t^2)+t^2*(L*t)*L+t^2*(L*t)*L*L+
        (L^2*t^4)*L+(2*L*t^2)*t*L := by gcongr
    _ ≤ _ := by
      have rem := mul_nonneg (mul_nonneg (pow_nonneg ht.le 3) (pow_nonneg hL0 3)) (sub_nonneg.mpr ht1)
      nlinarith only [rem]

end EoS.R3.Action

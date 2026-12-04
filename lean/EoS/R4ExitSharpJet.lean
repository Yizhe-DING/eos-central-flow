module

public import EoS.R4ExitEnergy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
namespace EoS.R4.Exit
open Filter Topology

private def gapRatio (z : ℝ) := if z=0 then 1/2 else gap z/z^2

private theorem gap_factor (z : ℝ) : gap z=z^2*gapRatio z := by
  by_cases h : z=0
  · simp [h,gap,gapRatio]
  · simp [gapRatio,h]; field_simp

private theorem ratio_zero : gapRatio 0=1/2 := by simp [gapRatio]

private theorem ratio_cont : ContinuousAt gapRatio 0 := by
  rw [Metric.continuousAt_iff]
  intro η hη
  refine ⟨min (1/2) (η/4),lt_min (by norm_num) (by positivity),?_⟩
  intro z hz
  have zh : |z|<min (1/2) (η/4) := by simpa [Real.dist_eq] using hz
  have h1 := (lt_min_iff.mp zh).1
  have h2 := (lt_min_iff.mp zh).2
  by_cases h : z=0
  · simp [h,hη]
  rw [Real.dist_eq,ratio_zero]
  simp only [gapRatio,h,ite_false]
  have est := Real.abs_log_sub_add_sum_range_le (x:= -z) (by rw [abs_neg]; linarith) 2
  norm_num [Finset.sum_range_succ] at est
  have e : |gap z-z^2/2|≤|z|^3/(1-|z|) := by
    convert est using 1
    unfold gap
    rw [←abs_neg]
    congr 1; ring
  have e' := (le_div_iff₀ (by linarith : 0<1-|z|)).mp e
  have b := mul_le_mul_of_nonneg_right (show 1/2≤1-|z| by linarith) (abs_nonneg (gap z-z^2/2))
  have vv : gap z/z^2-1/2=(gap z-z^2/2)/z^2 := by field_simp
  rw [vv,abs_div,abs_of_pos (sq_pos_of_ne_zero h),div_lt_iff₀ (sq_pos_of_ne_zero h)]
  have cubic : |z|^3=|z| * z^2 := by rw [←sq_abs z]; ring
  rw [cubic] at e'
  nlinarith only [b,e',mul_lt_mul_of_pos_right h2 (sq_pos_of_ne_zero h)]

abbrev ExitCoords := ℝ × ℝ × ℝ

/-- Two small perturbations of the same virial function give opposite order bounds. -/
def adjusted (j : ℝ) (ε q y : ℝ) :=
  en ε q y + (2+4*j)*y^3 + (-1/3+2*j)*y*q + (4/3)*y*pot ε q

private def coeff (j : ℝ) (p : ExitCoords) : Fin 7 → ℝ :=
  let ε := p.1
  let q := p.2.1
  let y := p.2.2
  let J := 2+4*j
  let U := -1/3+2*j
  let v := 1+2*y
  let a := y+y^2
  let s := q-2*ε
  let d := -v*s/2
  let c := (1+y)^2*(1+(4/3)*(y+d))
  let k := -3*J*v/2 + (8/3)*(1+y)
  let b := 2*(1+y)+y*(1+y)^2
  let H := v^2/4+gapRatio (-s)/2+J*v^2*(3*y+d)/4-(4/3)*v*a
  let Z := -U*v*(1+a)^2/2
  ![H+Z-(4/3)*v/2,c+k+U*b,4*gapRatio a*c-2*k-(4/3)*(1+2*gapRatio (2*y)),
    (4/3)*(v-1),-4*H-2*Z,4*H,-(4/3)*v/2]

private theorem coeff_cont (j : ℝ) (i : Fin 7) : ContinuousAt (fun p => coeff j p i) (0:ExitCoords) := by
  have a : ContinuousAt (fun p : ExitCoords => gapRatio (p.2.2+p.2.2^2)) 0 :=
    ratio_cont.comp_of_eq (by fun_prop) (by norm_num)
  have s : ContinuousAt (fun p : ExitCoords => gapRatio (-(p.2.1-2*p.1))) 0 :=
    ratio_cont.comp_of_eq (by fun_prop) (by norm_num)
  have y : ContinuousAt (fun p : ExitCoords => gapRatio (2*p.2.2)) 0 :=
    ratio_cont.comp_of_eq (by fun_prop) (by norm_num)
  fin_cases i <;> simp only [coeff] <;> fun_prop

private theorem coeff_base (j : ℝ) : coeff j 0 =
    ![-j,-2*j,12*j,0,(-7/3+2*j),2,-2/3] := by
  funext i; fin_cases i <;> norm_num [coeff,ratio_zero] <;> ring

/-- Exact defect before any large-amplitude or small-step truncation. -/
private theorem defect {ε q y Q Y : ℝ} (he : 0<ε) (hq : 0<q) (hy : |y|≤1/4) (hY : |Y|≤1/4)
    (Qeq : Q=q*(1+y+y^2)^2) (Yeq : Y=y+(1+2*y)*(ε-q/2)) (j : ℝ) :
    let V := en ε q y
    let P := pot ε q
    let C := coeff j (ε,q,y)
    adjusted j ε Q Y-adjusted j ε q y-(4/3)*ε*V =
      C 0*q^2+C 1*(q*y^2)+C 2*(ε*y^2)+C 3*(ε*P)+C 4*(ε*q)+C 5*ε^2+C 6*(q*P-q^2) := by
  obtain ⟨p,e⟩ := log_update he hq hy hY Qeq Yeq
  dsimp only at p e ⊢
  have n : normal y=(1+2*gapRatio (2*y))*y^2 := by rw [normal,gap_factor (2*y)]; ring
  have a1 := gap_factor (y+y^2)
  have s1 := gap_factor (-(q-2*ε))
  rw [a1] at p e
  rw [s1] at e
  unfold adjusted
  rw [show en ε Q Y=en ε q y+_ from eq_add_of_sub_eq' e]
  rw [show pot ε Q=pot ε q+_ from eq_add_of_sub_eq' p]
  rw [Yeq,Qeq,en,n]
  simp only [coeff,Matrix.cons_val]
  ring


/-- Uniform error in the smooth coefficients. The unsmoothed logarithmic
factor stays isolated in the last absolute value. -/
theorem sharp_coefficients (j η : ℝ) (hη : 0<η) :
    ∃ d K : ℝ, 0<d ∧ 0<K ∧ ∀ ε q y Q Y : ℝ, 0<ε → 0<q → |y|≤1/4 → |Y|≤1/4 →
    Q=q*(1+y+y^2)^2 → Y=y+(1+2*y)*(ε-q/2) → dist ((ε,q,y):ExitCoords) 0<d →
    |adjusted j ε Q Y-adjusted j ε q y-(4/3)*ε*en ε q y+j*(q^2+2*q*y^2-12*ε*y^2)| ≤
      η*(q^2+q*y^2+ε*en ε q y)+K*(ε*q+ε^2+|q*pot ε q-q^2|) := by
  let e := min 1 (η/8)
  have he : 0<e := lt_min zero_lt_one (by positivity)
  have close (i : Fin 7) : ∀ᶠ p in 𝓝 (0:ExitCoords), |coeff j p i-coeff j 0 i|<e := by
    filter_upwards [(coeff_cont j i) (Metric.ball_mem_nhds _ he)] with p hp
    exact (show dist (coeff j p i) (coeff j 0 i)<e from hp)
  have all := (Filter.eventually_all.mpr close)
  obtain ⟨d,hd,near⟩ := Metric.mem_nhds_iff.mp all
  let K := 10+|-7/3+2*j|
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨d,K,hd,hK,?_⟩
  intro ε q y Q Y hp hq hy hY hQ hn hb
  let C := coeff j (ε,q,y)
  let V := en ε q y
  let P := pot ε q
  have H := near (show ((ε,q,y):ExitCoords)∈Metric.ball 0 d from hb)
  have H' (i : Fin 7) : |C i-coeff j 0 i|≤e := (H i).le
  have h0 := H' 0; have h1 := H' 1; have h2 := H' 2; have h3 := H' 3
  have h4 := H' 4; have h5 := H' 5; have h6 := H' 6
  simp only [coeff_base,Matrix.cons_val,sub_zero] at h0 h1 h2 h3 h4 h5 h6
  have hP : 0≤P := (pot_bounds hp hq).1
  have yV : y^2≤V := by dsimp [V,en]; linarith only [(normal_bounds hy).1,hP]
  have pV : P≤V := by dsimp [V,en,P]; linarith only [(normal_bounds hy).1,sq_nonneg y]
  have e1 : e≤1 := min_le_left .. 
  have eη : e≤η/8 := min_le_right ..
  have H4 : |C 4|≤K := by
    obtain ⟨a,b⟩ := abs_le.mp h4
    dsimp [K]; rw [abs_le]
    constructor <;> linarith only [a,b,e1,le_abs_self (-7/3+2*j),neg_abs_le (-7/3+2*j)]
  have H5 : |C 5|≤K := by
    obtain ⟨a,b⟩ := abs_le.mp h5
    dsimp [K]; rw [abs_le]
    constructor <;> linarith only [a,b,e1,abs_nonneg (-7/3+2*j)]
  have H6 : |C 6|≤K := by
    obtain ⟨a,b⟩ := abs_le.mp h6
    dsimp [K]; rw [abs_le]
    constructor <;> linarith only [a,b,e1,abs_nonneg (-7/3+2*j)]
  have pos (c w : ℝ) (hw : 0≤w) (m : ℝ) (h : |c|≤m) :
      -(m*w)≤c*w ∧ c*w≤m*w := by
    obtain ⟨a,b⟩ := abs_le.mp h
    simpa using And.intro (mul_le_mul_of_nonneg_right a hw) (mul_le_mul_of_nonneg_right b hw)
  have A := pos _ _ (sq_nonneg q) _ h0
  have B := pos _ _ (mul_nonneg hq.le (sq_nonneg y)) _ h1
  have D := pos _ _ (mul_nonneg hp.le (sq_nonneg y)) _ h2
  have E := pos _ _ (mul_nonneg hp.le hP) _ h3
  have F := pos _ _ (mul_nonneg hp.le hq.le) _ H4
  have G := pos _ _ (sq_nonneg ε) _ H5
  have T : |C 6*(q*P-q^2)|≤K*|q*P-q^2| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right H6 (abs_nonneg _)
  have vv : 0≤V := hP.trans pV
  have a1 := mul_le_mul_of_nonneg_right eη (sq_nonneg q)
  have a2 := mul_le_mul_of_nonneg_right eη (mul_nonneg hq.le (sq_nonneg y))
  have a3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left yV hp.le) he.le
  have a4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pV hp.le) he.le
  have a5 := mul_le_mul_of_nonneg_right eη (mul_nonneg hp.le vv)
  have E0 := defect hp hq hy hY hQ hn j
  change adjusted j ε Q Y-adjusted j ε q y-(4/3)*ε*V= _ at E0
  change |adjusted j ε Q Y-adjusted j ε q y-(4/3)*ε*V+_|≤_ 
  rw [E0,abs_le]
  change -(η*(q^2+q*y^2+ε*V)+K*(ε*q+ε^2+|q*P-q^2|))≤_ ∧ _≤η*(q^2+q*y^2+ε*V)+K*(ε*q+ε^2+|q*P-q^2|)
  obtain ⟨L0,H0⟩ := A; obtain ⟨L1,H1⟩ := B; obtain ⟨L2,H2⟩ := D; obtain ⟨L3,H3⟩ := E
  obtain ⟨L4,H4'⟩ := F; obtain ⟨L5,H5'⟩ := G; obtain ⟨L6,H6'⟩ := abs_le.mp T
  have sq := mul_nonneg hη.le (sq_nonneg q)
  have qy := mul_nonneg hη.le (mul_nonneg hq.le (sq_nonneg y))
  have ep := mul_nonneg hη.le (mul_nonneg hp.le vv)
  constructor <;> linarith only [L0,L1,L2,L3,L4,L5,L6,H0,H1,H2,H3,H4',H5',H6',a1,a2,a3,a4,a5,sq,qy,ep]

end EoS.R4.Exit

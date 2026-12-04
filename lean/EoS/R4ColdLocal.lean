module

public import EoS.R4ColdFinish
@[expose] public section
noncomputable section
namespace EoS.R4.Cold
open Set

theorem cold_local : ColdLocalStatement := by
  intro D T Y hT flow
  obtain ⟨B,K,ρ₀,b1,k1,rp,r1,ycap,coef,lip,tilt,ref⟩ := tube_constants D T Y hT flow
  let box : Set Ratios := Icc (fun _ => -B) (fun _ => B)
  obtain ⟨J,j1,chart⟩ := chart_bounds D box isCompact_Icc
  let A := max K (max J (Real.exp J))
  have kA : K≤A := le_max_left _ _
  have jA : J≤A := (le_max_left _ _).trans (le_max_right _ _)
  have exA : Real.exp J≤A := (le_max_right _ _).trans (le_max_right _ _)
  have a1 := k1.trans kA
  have ap : 0<A := by linarith
  have kp : 0<K := by linarith
  let τ := min (1/J) (min (1/(16*A^2)) (ρ₀/(4*A)))
  have tp : 0<τ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let ρ := min (ρ₀/2) (τ/2)
  have ρp : 0<ρ := lt_min (by positivity) (by positivity)
  let U := 20*(A+1)^2
  have up : 0<U := by dsimp [U]; positivity
  have aU : A≤U := by dsimp [U]; nlinarith only [sq_nonneg A,ap.le]
  have u1 := a1.trans aU
  have ck : 16*K≤U := by dsimp [U]; nlinarith only [kA,sq_nonneg A,ap.le]
  have uk : 2*K*A+J≤U := by
    dsimp [U]; nlinarith only [mul_le_mul_of_nonneg_right kA ap.le,jA,sq_nonneg A,ap.le]
  let L := max (4*U^2) (max (8/τ^2) (max (20*(K+1)^2) (max (4*K) (2*A^2+2))))
  have gL : 4*U^2≤L := le_max_left _ _
  have tL : 8/τ^2≤L := (le_max_left _ _).trans (le_max_right _ _)
  have subL : max (20*(K+1)^2) (max (4*K) (2*A^2+2)) ≤ L :=
    (le_max_right _ _).trans (le_max_right _ _)
  have sL := (le_max_left _ _).trans subL
  have kL : 4*K≤L := (le_max_left _ _).trans ((le_max_right _ _).trans subL)
  have aL : 2*A^2+2≤L := (le_max_right _ _).trans ((le_max_right _ _).trans subL)
  have l1 : 1≤L := by nlinarith only [k1,kL]
  have lp : 0<L := by linarith
  let S := 16*(K+1)^2
  refine ⟨L,ρ,S,l1,ρp,?_,?_⟩
  · intro ε E x he he1 hE hx
    have cap := ycap 0 (left_mem_Icc.mpr hT)
    obtain ⟨hc,_,_,hb,_⟩ := coef (Y 0) (by linarith)
    exact (seed_radius k1 he he1 hE hx hc hb).trans (mul_le_mul_of_nonneg_right sL (Real.sqrt_nonneg _))
  intro ε t he eL t0 tT p xn near
  let x := p.x
  let r := p.r
  let z := p.z
  let N := ε+x^2
  let Q := ε+r^2+x^2
  let d := Real.sqrt Q
  let v := ratios ε d x r z
  let q := gd D ε p
  let Z := nextZ D (d,v)
  have ep : ε≤1 := eL.trans ((div_le_one lp).mpr l1)
  have np : 0<N := by dsimp [N]; positivity
  have qp : 0<Q := by dsimp [Q]; positivity
  have dp : 0<d := Real.sqrt_pos.mpr qp
  have dsq : d^2=Q := Real.sq_sqrt qp.le
  have time : t∈Icc 0 T := ⟨t0,by linarith⟩
  have es : ε≤τ^2/8 := by
    have le := eL.trans (one_div_le_one_div_of_le (by positivity : 0<8/τ^2) tL)
    convert le using 1; field_simp
  have xr : |r|+|x| ≤ ρ := by linarith only [near,abs_nonneg (p.z-Y t)]
  have ds : d≤τ := (Real.sqrt_le_iff).mpr ⟨tp.le,by
    have sm := xr.trans (min_le_right _ _)
    have sq := pow_le_pow_left₀ (add_nonneg (abs_nonneg r) (abs_nonneg x)) sm 2
    dsimp only [Q]; nlinarith only [sq,sq_abs r,sq_abs x,mul_nonneg (abs_nonneg r) (abs_nonneg x),es,sq_nonneg τ]⟩
  have dx : |x|≤d := (Real.le_sqrt (abs_nonneg _) qp.le).mpr (by dsimp only [Q]; nlinarith only [sq_abs x,he.le,sq_nonneg r])
  have dr : |r|≤d := (Real.le_sqrt (abs_nonneg _) qp.le).mpr (by dsimp only [Q]; nlinarith only [sq_abs r,he.le,sq_nonneg x])
  have en : ε≤N := by dsimp [N]; linarith [sq_nonneg x]
  have nq : N≤Q := by dsimp [N,Q]; linarith [sq_nonneg r]
  have dJ := ds.trans (min_le_left _ _)
  have dA : d≤1/(16*A^2) := ds.trans ((min_le_right _ _).trans (min_le_left _ _))
  have dρ : d≤ρ₀/(4*A) := ds.trans ((min_le_right _ _).trans (min_le_right _ _))
  have d1 : d≤1 := dJ.trans ((div_le_one (by linarith : 0<J)).mpr j1)
  have nsmall : N≤d := nq.trans (by nlinarith only [dsq,mul_le_mul_of_nonneg_left d1 dp.le])
  have nd1 := nsmall.trans d1
  have smallA := (le_div_iff₀ (show 0<16*A^2 by positivity)).mp dA
  have smallρ := (le_div_iff₀ (show 0<4*A by positivity)).mp dρ
  have nz : |z-Y t|≤ρ := by linarith only [near,abs_nonneg p.r,abs_nonneg p.x]
  have within (w : ℝ) (hw : |w-Y t|≤ρ₀) : |w|≤B := by
    have tri := abs_add_le (w-Y t) (Y t); rw [sub_add_cancel] at tri
    linarith only [tri,ycap t time,hw,r1]
  have znear : |z-Y t| ≤ ρ₀ := nz.trans ((min_le_left _ _).trans (by linarith))
  have zb := within z znear
  have vbox : v∈box := by
    have ve : |ε/N|≤1 := by rw [abs_of_pos (div_pos he np),div_le_one np]; exact en
    have vx : |x^2/N|≤1 := by rw [abs_of_nonneg (by positivity : 0≤x^2/N),div_le_one np]; dsimp [N]; linarith
    have vn : |N/d^2|≤1 := by rw [abs_of_pos (div_pos np (sq_pos_of_pos dp)),dsq,div_le_one qp];exact nq
    have x1 : |x/d|≤1 := by rwa [abs_div,abs_of_pos dp,div_le_one dp]
    have r1' : |r/d|≤1 := by rwa [abs_div,abs_of_pos dp,div_le_one dp]
    have vB (i : Fin 6) : |v i|≤B := by
      fin_cases i <;> first | exact zb | exact x1.trans b1 | exact r1'.trans b1 | exact ve.trans b1 | exact vx.trans b1 | exact vn.trans b1
    exact ⟨fun i => (abs_le.mp (vB i)).1,fun i => (abs_le.mp (vB i)).2⟩
  obtain ⟨mpos,ejet,rrr,zrr,logm⟩ := chart d v dp.le dJ vbox
  obtain ⟨sx,sr,sz,sZ⟩ := physical_step D ε d x r z he dp.ne' np.ne'
  change q.x= -x*mult D (d,v) at sx
  change q.r=r+N*rRate D (d,v) at sr
  change q.z=z+N*zRate D (d,v) at sz
  have qn : q.x≠0 := sx ▸ mul_ne_zero (neg_ne_zero.mpr xn) mpos.ne'
  have rzero := (rates_zero D v).2.1
  have zzero := (rates_zero D v).2.2
  have ne : N*v 3=ε := by change N*(ε/N)=ε; field_simp
  have nx : N*v 4=x^2 := by change N*(x^2/N)=x^2; field_simp
  have rmap : |q.r-r-slope D z*(ε*beta D z-x^2/2)| ≤ N*J*d := by
    have hh := mul_le_mul_of_nonneg_left rrr np.le
    rw [←abs_of_pos np,←abs_mul,rzero] at hh
    change |N*(rRate D (d,v)-slope D z*(v 3*beta D z-v 4/2))| ≤ _ at hh
    convert hh using 1
    · congr 1; rw [sr]; linear_combination (slope D z*beta D z)*ne-(slope D z/2)*nx
    · rw [abs_of_pos np]; ring
  have zmap : |q.z-z-ε*speed D z| ≤ N*J*d := by
    have hh := mul_le_mul_of_nonneg_left zrr np.le
    rw [←abs_of_pos np,←abs_mul,zzero] at hh
    change |N*(zRate D (d,v)-v 3*speed D z)| ≤ _ at hh
    convert hh using 1
    · congr 1; rw [sz]; linear_combination speed D z*ne
    · rw [abs_of_pos np]; ring
  obtain ⟨cz,vz,az,bz,slo⟩ := coef z zb
  have vA := vz.trans kA
  have aA := az.trans kA
  have bA := bz.trans kA
  have zmove : |q.z-z|≤2*A*N := by
    have tri := abs_add_le (q.z-z-ε*speed D z) (ε*speed D z)
    rw [sub_add_cancel,abs_mul,abs_of_pos he] at tri
    have ee := mul_le_mul_of_nonneg_left vA he.le
    have jy := mul_le_mul_of_nonneg_left (mul_le_mul jA d1 dp.le ap.le) np.le
    nlinarith only [tri,zmap,ee,jy,mul_le_mul_of_nonneg_left en ap.le]
  have zhalf : |q.z-z|≤ρ₀/2 := by
    nlinarith only [zmove,smallρ,mul_le_mul_of_nonneg_left nsmall ap.le]
  have qq : |q.z-Y t|≤ρ₀ := by
    have tri := abs_add_le (q.z-z) (z-Y t)
    rw [sub_add_sub_cancel] at tri
    linarith only [tri,zhalf,nz.trans (min_le_left _ _)]
  have qz := within _ qq
  have multCap : mult D (d,v) ≤ A := by
    have result := Real.exp_le_exp.mpr (le_trans (le_abs_self _) logm)
    rw [Real.exp_log mpos] at result
    exact result.trans exA
  have xB : |q.x|≤d*A := by
    rw [sx,abs_mul,abs_neg,abs_of_pos mpos]
    exact mul_le_mul dx multCap mpos.le dp.le
  have small {w X : ℝ} (cw : |cubic D w|≤K) (sX : |X|≤d*A) :
      |cubic D w*X|≤1/8 := by
    have bh := mul_le_mul (cw.trans kA) sX (abs_nonneg _) ap.le
    rw [abs_mul]
    nlinarith only [bh,smallA]
  have xbound : |x|≤d*A := dx.trans (by nlinarith only [mul_le_mul_of_nonneg_left a1 dp.le])
  have co := energy_coercive D K ε p he xn k1 (tilt t time z znear) ((le_abs_self _).trans bz) (small cz xbound)
  have co' := energy_coercive D K ε q he qn k1 (tilt t time q.z qq) ((le_abs_self _).trans (coef _ qz).2.2.2.1)
    (small (coef _ qz).1 xB)
  let H := coldEnergy D S ε p
  let H' := coldEnergy D S ε q
  let ℓ := Real.log (|x|/Real.sqrt ε)
  have co0 : Q+ε*|ℓ|≤16*K*H := co
  have ch : 0≤H := nonneg_of_mul_nonneg_right
    ((add_nonneg qp.le (mul_nonneg he.le (abs_nonneg _))).trans co0) (by positivity : 0<16*K)
  have cho : q.r^2+q.x^2≤16*K*H' := by
    change _≤16*K*H' at co'
    linarith only [co',he.le,mul_nonneg he.le (abs_nonneg (Real.log (|q.x|/Real.sqrt ε)))]
  have ch' : 0≤H' := nonneg_of_mul_nonneg_right ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans cho) (by positivity : 0<16*K)
  have energy := energy_step D S ε d x r z he dp.ne' xn mpos
  change H'-H=N*energyJet D (d,v)-ε*(beta D q.z-beta D z)*ℓ at energy
  have cost : H'-H≤U*N*(Q+ε*|ℓ|) := by
    have eJ := (le_abs_self _).trans ejet
    rw [dsq] at eJ
    have bd := (lip q.z z qz zb).1.trans (mul_le_mul_of_nonneg_left zmove kp.le)
    have clog := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bd (abs_nonneg ℓ)) he.le
    have ncl := neg_le_abs (ε*(beta D q.z-beta D z)*ℓ)
    rw [abs_mul,abs_mul,abs_of_pos he] at ncl
    have good : J≤U := jA.trans aU
    have main : 2*K*A≤U := by linarith only [uk,j1]
    nlinarith only [energy,mul_le_mul_of_nonneg_left eJ np.le,clog,ncl,
      mul_le_mul_of_nonneg_right good (mul_nonneg np.le qp.le),
      mul_le_mul_of_nonneg_right main (mul_nonneg np.le (mul_nonneg he.le (abs_nonneg ℓ)))]
  have normal : q.r-r≤L*ε-x^2/L := by
    have lo := (abs_le.mp rmap).2
    have ab := (le_abs_self _).trans (abs_mul (slope D z) (beta D z) ▸
      mul_le_mul aA bA (abs_nonneg _) ap.le)
    have jd : J*d ≤ 1/(4*K) := by
      rw [le_div_iff₀ (show 0<4*K by positivity)]
      nlinarith only [smallA,mul_le_mul_of_nonneg_right (mul_le_mul jA kA kp.le ap.le) dp.le]
    have pay := mul_le_mul_of_nonneg_left jd np.le
    dsimp only [N] at pay lo
    have a4 : 1/(4*K)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    have ldiv := one_div_le_one_div_of_le (show 0<4*K by positivity) kL
    have eq1 : 1/K = 4*(1/(4*K)) := by field_simp
    rw [eq1] at slo
    have squeeze := mul_le_mul_of_nonneg_right slo (sq_nonneg x)
    have right := mul_le_mul_of_nonneg_right ldiv (sq_nonneg x)
    have cost' := mul_le_mul_of_nonneg_left ab he.le
    have gain := mul_le_mul_of_nonneg_left a4 he.le
    have upper := mul_le_mul_of_nonneg_right aL he.le
    rw [show x^2/L=(1/L)*x^2 by ring]
    nlinarith only [lo,pay,squeeze,right,cost',gain,upper,mul_nonneg (sq_nonneg A) he.le,he.le]
  have rbound : |q.r|≤L := by
    have ae := mul_le_mul_of_nonneg_left bA he.le
    have fG : |ε*beta D z-x^2/2|≤(A+1)*N := by
      have hh := abs_sub (ε*beta D z) (x^2/2)
      rw [abs_mul,abs_of_pos he,abs_of_nonneg (by positivity : 0≤x^2/2)] at hh
      dsimp only [N] at *
      nlinarith only [hh,ae,mul_nonneg ap.le (sq_nonneg x),he.le,sq_nonneg x]
    have prod := mul_le_mul aA fG (abs_nonneg _) ap.le
    rw [←abs_mul] at prod
    have tri := abs_add_le (q.r-r-slope D z*(ε*beta D z-x^2/2)) (slope D z*(ε*beta D z-x^2/2))
    rw [sub_add_cancel] at tri
    have raw := abs_add_le (q.r-r) r
    rw [sub_add_cancel] at raw
    have one := mul_le_mul_of_nonneg_left (mul_le_mul jA d1 dp.le ap.le) np.le
    change _ ≤ L
    nlinarith only [tri,raw,prod,rmap,one,mul_le_mul_of_nonneg_left nd1 (show 0≤A*(A+1) by positivity),
      mul_le_mul_of_nonneg_left nd1 ap.le,dr,d1,gL,aU,u1,mul_le_mul_of_nonneg_left u1 up.le,
      mul_le_mul aU aU ap.le up.le,a1]
  have ztarget : |q.z-Y (t+ε)| ≤ (1+U*ε)*|z-Y t|+U*N*Real.sqrt Q+U*ε^2 := by
    have refE := ref t ε t0 he.le tT
    have lf := (lip z (Y t) zb (within _ (by simpa using ρp.le.trans (le_trans (min_le_left _ _) (by linarith : ρ₀/2≤ρ₀))))).2
    have sum : q.z-Y (t+ε) = (q.z-z-ε*speed D z)+(z-Y t)+ε*(speed D z-speed D (Y t))
      -(Y (t+ε)-Y t-ε*speed D (Y t)) := by ring
    rw [sum]
    calc
      _ ≤ |q.z-z-ε*speed D z|+|z-Y t|+ε*|speed D z-speed D (Y t)|+|Y (t+ε)-Y t-ε*speed D (Y t)| := by
        grw [abs_sub,abs_add_le,abs_add_le];rw [abs_mul,abs_of_pos he]
      _ ≤ _ := by
        change |q.z-z-ε*speed D z| ≤ N*J*Real.sqrt Q at zmap
        nlinarith only [zmap,refE,mul_le_mul_of_nonneg_left lf he.le,
          mul_le_mul_of_nonneg_right (kA.trans aU) (mul_nonneg he.le (abs_nonneg (z-Y t))),
          mul_le_mul_of_nonneg_right (kA.trans aU) (sq_nonneg ε),
          mul_le_mul_of_nonneg_right (jA.trans aU) (mul_nonneg np.le (Real.sqrt_nonneg Q))]
  obtain ⟨size,grow,slide⟩ := step_budget (D:=D) (p:=p) (q:=q) (S:=S) u1 he ep
    (co0.trans (mul_le_mul_of_nonneg_right ck ch)) (cho.trans (mul_le_mul_of_nonneg_right ck ch')) cost ztarget
  let rad := coldRadius D S ε p
  have rp' : 0≤rad := Real.sqrt_nonneg _
  have rq' : 0≤coldRadius D S ε q := Real.sqrt_nonneg _
  refine ⟨qn,rbound,size.trans (mul_le_mul_of_nonneg_right gL rq'),normal,?_,?_⟩
  · exact grow.trans (mul_le_mul_of_nonneg_right
      (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right gL np.le)) rp')
  · change |q.z-Y (t+ε)|≤(1+L*ε)*|z-Y t|+L*N*rad
    exact slide.trans (add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right gL he.le)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right gL np.le) rp'))

end EoS.R4.Cold

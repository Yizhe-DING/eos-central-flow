module

public import EoS.R3QuarticBounds
public import EoS.R3QuarticStep

@[expose] public section
noncomputable section
namespace EoS.R3.Action

/-- Bootstrap compactness with the corrected area itself, while accumulating the
    actual tangential clock. This avoids an assumed bound on the quartic trajectory. -/
theorem quartic_from_local (proper : AreaCoerciveStatement) (model : QuarticLocalStatement) :
    QuarticDriftStatement := by
  intro ψ hψ T M η hT hM hη
  obtain ⟨C,corr⟩ := model ψ hψ
  obtain ⟨U,hU,seed⟩ := seed_F_bound M hM
  let B := T+2
  have hB : 1 ≤ B := by dsimp [B]; linarith
  let G := Real.exp (16*ψ*(B*T))
  have g1 : 1 ≤ G := Real.one_le_exp (by dsimp [B]; positivity)
  let Q := (U+2)*G+2
  have hQ : 0 ≤ Q := by dsimp [Q,G]; positivity
  obtain ⟨K,hK,coer⟩ := proper B hB Q hQ
  let R := max B K
  have hR : 1 ≤ R := hB.trans (le_max_left _ _)
  obtain ⟨B',hBR,jump⟩ := quartic_step_box hψ R hR
  obtain ⟨L,hL,law⟩ := corr B' (hR.trans hBR)
  let D := T*K+1
  let H := L+T*L*G+G*L+U*G*(16*ψ)*(T*D)+1
  have hD : 0 < D := by dsimp [D]; positivity
  have hH : 0 < H := by dsimp [H,G]; positivity
  let W := 2+2*(T+1)*(K+L)
  have hW : 0 < W := by dsimp [W]; positivity
  let ρ := min (1/W) (η/H)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  refine ⟨ρ^2,sq_pos_of_pos hρ,?_⟩
  intro ε E x he he' hE hEM hx k hk
  let t := Real.sqrt ε
  have ht : 0 < t := Real.sqrt_pos.mpr he
  have hs : t^2=ε := Real.sq_sqrt he.le
  have hcap : t ≤ ρ := Real.sqrt_le_iff.mpr ⟨hρ.le,he'⟩
  have small := (le_div_iff₀ hW).mp (hcap.trans (min_le_left _ _))
  have bound : 1 ≤ W ∧ L ≤ W ∧ 2*T*K ≤ W ∧ T*L ≤ W := by
    dsimp [W]; constructor <;> (try constructor) <;> (try constructor) <;>
      nlinarith only [hK,hL,hT,mul_nonneg hT (by linarith : 0 ≤ L),mul_nonneg hT (by linarith : 0 ≤ K)]
  have t1 : t ≤ 1 := by nlinarith only [small,mul_le_mul_of_nonneg_left bound.1 ht.le]
  have tL : t*L ≤ 1 := (mul_le_mul_of_nonneg_left bound.2.1 ht.le).trans small
  have tL' : t ≤ 1/L := (le_div_iff₀ (by linarith : 0 < L)).mpr tL
  have tK : T*K*t ≤ 1/2 := by nlinarith only [small,mul_le_mul_of_nonneg_left bound.2.2.1 ht.le]
  have tTL : T*L*t ≤ 1 := by nlinarith only [small,mul_le_mul_of_nonneg_left bound.2.2.2 ht.le]
  let o := quarticOrbit ψ ε x
  let b (i : ℕ) := phaseB (o i)
  let l (i : ℕ) := phaseL t (o i)
  let u (i : ℕ) := phaseU t (o i)
  let F (i : ℕ) := envF (b i) (l i) (u i)
  let Z (i : ℕ) := F i+t*C (b i) (l i) (u i)
  let s (i : ℕ) := (i:ℝ)*ε
  let w : ℕ → ℝ := Nat.rec 0 (fun i a => a+b i*ε)
  let g (i : ℕ) := Real.exp (16*ψ*w i)
  have s0 : s 0=0 := by simp [s]
  have sn (i : ℕ) : s (i+1)=s i+ε := by simp [s,add_mul]
  have spos (i : ℕ) : 0 ≤ s i := by dsimp [s]; positivity
  have wn (i : ℕ) : w (i+1)=w i+b i*ε := rfl
  have gn (i : ℕ) : g (i+1)=Real.exp (16*ψ*b i*ε)*g i := by
    dsimp only [g]; rw [wn,←Real.exp_add]; congr 1; ring
  have gp (i : ℕ) : 0 < g i := Real.exp_pos _
  have g0 : g 0=1 := by simp [g,w]
  have b0 : b 0=1 := by simp [b,o,quarticOrbit,phaseB]
  have l0 : l 0= -E := by simp [l,o,quarticOrbit,phaseL,t,hx,(Real.sqrt_pos.mpr he).ne']
  have u0 : u 0=0 := by simp [u,o,quarticOrbit,phaseU]
  have F0 : |F 0| ≤ U := by simpa only [F,b0,l0,u0] using seed E hE hEM
  have UQ : U ≤ Q := by dsimp [Q]; nlinarith only [g1,mul_le_mul_of_nonneg_left g1 (show 0 ≤ U+2 by linarith)]
  have Bsub : B ≤ B' := (le_max_left _ _).trans hBR
  have Ksub : K ≤ B' := (le_max_right _ _).trans hBR
  have box (i : ℕ) (lo : 1/2 ≤ b i) (hi : b i ≤ B) (hf : F i ≤ Q) :=
    coer (b i) (l i) (u i) lo hi hf
  have gap (i : ℕ) (lo : 1/2 ≤ b i) (hi : b i ≤ B) (hl : |l i| ≤ B') (hu : |u i| ≤ B') :
      |Z i-F i| ≤ t*L := by
    have hb : |b i| ≤ B' := by rw [abs_of_nonneg (by linarith : 0 ≤ b i)]; exact hi.trans Bsub
    simpa [Z,abs_mul,abs_of_pos ht] using mul_le_mul_of_nonneg_left
      (law (b i) (l i) (u i) lo hb hl hu).1 ht.le
  have bz (i : ℕ) (hi : s i ≤ T) (hb : |b i-(1+s i)| ≤ s i*K*t) :
      1/2 ≤ b i ∧ b i ≤ B := by
    have sm : s i*K*t ≤ 1/2 := (by gcongr : s i*K*t ≤ T*K*t).trans tK
    obtain ⟨a,c⟩ := abs_le.mp (hb.trans sm)
    dsimp [B]; constructor <;> linarith [spos i]
  have zstart : |Z 0-F 0| ≤ t*L := by
    have lo : 1/2 ≤ b 0 := by rw [b0]; norm_num
    have hi : b 0 ≤ B := b0.le.trans hB
    obtain ⟨a,c⟩ := box 0 lo hi ((le_abs_self _).trans (F0.trans UQ))
    exact gap 0 lo hi (a.trans Ksub) (c.trans Ksub)
  have z0 : |Z 0| ≤ U+1 := by
    have v := abs_add_le (Z 0-F 0) (F 0); rw [sub_add_cancel] at v; linarith
  have main (i : ℕ) (hi : s i ≤ T) :
      (o i).x ≠ 0 ∧ F i ≤ Q ∧ |b i-(1+s i)| ≤ s i*K*t ∧
      0 ≤ w i ∧ w i ≤ B*s i ∧
      |Z i-g i*Z 0| ≤ s i*L*t*g i := by
    induction i with
    | zero =>
      have nz : x ≠ 0 := abs_pos.mp (hx ▸ mul_pos (Real.sqrt_pos.mpr he) (Real.exp_pos _))
      refine ⟨nz,(le_abs_self _).trans (F0.trans UQ),?_⟩
      simp [s0,b0,w,g0]
    | succ i ih =>
      have si := sn i
      have hi' : s i ≤ T := by linarith
      obtain ⟨nz,hf,clock,wp,wB,err⟩ := ih hi'
      obtain ⟨lo,up⟩ := bz i hi' clock
      obtain ⟨hl,hu⟩ := box i lo up hf
      have bp : 0 ≤ b i := by linarith
      have ba : |b i| ≤ B := by rwa [abs_of_nonneg bp]
      have raw := quartic_phase_step hψ ht (o i) nz
      dsimp only at raw
      rw [hs] at raw
      change (o (i+1)).x ≠ 0 ∧ b (i+1) = b i+ε*(1+t*u i) ∧
        l (i+1)=quarticFastL ψ t (l i) (u i) ∧ u (i+1)=fastP 0 (b i) t (l i) (u i) at raw
      obtain ⟨nz',bn,ln,un⟩ := raw
      have clock' : |b (i+1)-(1+s (i+1))| ≤ s (i+1)*K*t := by
        rw [bn,si,show b i+ε*(1+t*u i)-(1+(s i+ε)) = (b i-(1+s i))+ε*t*u i by ring]
        have v := abs_add_le (b i-(1+s i)) (ε*t*u i)
        rw [abs_mul,abs_of_pos (mul_pos he ht)] at v
        nlinarith only [v,clock,mul_le_mul_of_nonneg_left hu (mul_pos he ht).le]
      obtain ⟨lo',up'⟩ := bz (i+1) hi clock'
      have wp' : 0 ≤ w (i+1) := by rw [wn]; positivity
      have wB' : w (i+1) ≤ B*s (i+1) := by
        rw [wn,si]; nlinarith only [wB,mul_le_mul_of_nonneg_right up he.le]
      have local' := (law (b i) (l i) (u i) lo (ba.trans Bsub) (hl.trans Ksub) (hu.trans Ksub)).2.2 t ht tL'
      dsimp only at local'
      rw [←ln,←un,hs,←bn] at local'
      change |Z (i+1)-Real.exp (16*ψ*b i*ε)*Z i| ≤ L*t^3 at local'
      have expge : 1 ≤ g (i+1) := Real.one_le_exp (by positivity)
      let a := Real.exp (16*ψ*b i*ε)
      have ag : 0 ≤ a := (Real.exp_pos _).le
      have next : g (i+1)=a*g i := gn i
      have err' : |Z (i+1)-g (i+1)*Z 0| ≤ s (i+1)*L*t*g (i+1) := by
        have v := abs_add_le (Z (i+1)-a*Z i) (a*(Z i-g i*Z 0))
        rw [abs_mul,abs_of_nonneg ag] at v
        have eqn : Z (i+1)-g (i+1)*Z 0 = (Z (i+1)-a*Z i)+a*(Z i-g i*Z 0) := by rw [next]; ring
        rw [eqn,si,next]
        have hprod := mul_le_mul_of_nonneg_left err ag
        have hrem := mul_le_mul_of_nonneg_left expge (show 0 ≤ L*t^3 by positivity)
        rw [next] at hrem
        change |Z (i+1)-a*Z i| ≤ L*t^3 at local'
        rw [←hs]
        linarith only [v,local',hprod,hrem]
      have gcap : g (i+1) ≤ G := Real.exp_le_exp.mpr (by
        have hBT := wB'.trans (mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ B))
        exact mul_le_mul_of_nonneg_left hBT (by positivity))
      have c0 := jump t (b i) (l i) (u i) ht.le t1 (ba.trans (le_max_left _ _))
        (hl.trans (le_max_right _ _)) (hu.trans (le_max_right _ _))
      have near := gap (i+1) lo' up' (ln ▸ c0.1) (un ▸ c0.2)
      have paid : s (i+1)*L*t ≤ 1 := (by gcongr : s (i+1)*L*t ≤ T*L*t).trans tTL
      have ecap := mul_le_mul paid gcap (gp (i+1)).le (by norm_num)
      have initcap := (mul_le_mul_of_nonneg_left (le_abs_self (Z 0)) (gp (i+1)).le).trans
        (mul_le_mul gcap z0 (abs_nonneg _) (show 0 ≤ G from (Real.exp_pos _).le))
      refine ⟨nz',?_,clock',wp',wB',err'⟩
      dsimp [Q]
      linarith only [(abs_le.mp near).1,(abs_le.mp (err'.trans ecap)).2,initcap,tL]
  have all := main k hk
  have clos (i : ℕ) (hi : s i ≤ T) : |w i-(s i+(s i)^2/2)| ≤ s i*D*t := by
    induction i with
    | zero => simp [w,s0]
    | succ i ih =>
      have hi' : s i ≤ T := by rw [sn] at hi; linarith
      have prev := ih hi'
      have clock := (main i hi').2.2.1
      rw [wn,sn,show w i+b i*ε-(s i+ε+(s i+ε)^2/2) =
        (w i-(s i+(s i)^2/2)) + ε*(b i-(1+s i))-ε^2/2 by ring]
      have v := abs_sub (w i-(s i+(s i)^2/2)+ε*(b i-(1+s i))) (ε^2/2)
      have v' := abs_add_le (w i-(s i+(s i)^2/2)) (ε*(b i-(1+s i)))
      rw [abs_mul,abs_of_pos he] at v'
      rw [abs_of_nonneg (by positivity : 0 ≤ ε^2/2)] at v
      have eet : ε ≤ t := by rw [←hs]; nlinarith only [mul_le_mul_of_nonneg_left t1 ht.le]
      have cs : ε*(s i*K*t) ≤ ε*(T*K*t) := by gcongr
      dsimp [D] at prev ⊢
      nlinarith only [v,v',prev, mul_le_mul_of_nonneg_left clock he.le,cs,mul_le_mul_of_nonneg_left eet he.le,
        mul_nonneg he.le ht.le]
  have sT : s k ≤ T := hk
  obtain ⟨_,hf,clock,wp,wB,err⟩ := all
  obtain ⟨lo,up⟩ := bz k sT clock
  obtain ⟨hl,hu⟩ := box k lo up hf
  have near := gap k lo up (hl.trans Ksub) (hu.trans Ksub)
  have wcap : w k ≤ B*T := wB.trans (mul_le_mul_of_nonneg_left sT (by linarith))
  have scap : s k+(s k)^2/2 ≤ B*T := by
    have hsq := mul_self_le_mul_self (spos k) sT
    dsimp [B]; nlinarith only [hsq,sT,hT,sq_nonneg T]
  have gcap : g k ≤ G := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left wcap (by positivity))
  let ref := quarticGain ψ (s k)
  have dg : |g k-ref| ≤ G*(16*ψ)*(T*D*t) := by
    have v := quartic_exp_lipschitz (mul_le_mul_of_nonneg_left wcap (show 0 ≤ 16*ψ by positivity))
      (mul_le_mul_of_nonneg_left scap (show 0 ≤ 16*ψ by positivity))
    rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 16*ψ)] at v
    have d := (clos k hk).trans (show s k*D*t ≤ T*D*t by gcongr)
    rw [mul_assoc G] 
    exact v.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d (by positivity)) (Real.exp_pos _).le)
  have ec : s k*L*t*g k ≤ T*L*t*G := by gcongr
  have a1 := abs_add_le (F k-Z k) ((Z k-g k*Z 0) + (g k*(Z 0-F 0) + (g k-ref)*F 0))
  have a2 := abs_add_le (Z k-g k*Z 0) (g k*(Z 0-F 0)+(g k-ref)*F 0)
  have a3 := abs_add_le (g k*(Z 0-F 0)) ((g k-ref)*F 0)
  rw [abs_sub_comm (F k)] at a1
  rw [abs_mul,abs_of_pos (gp k),abs_mul] at a3
  have p1 := mul_le_mul gcap zstart (abs_nonneg _) (Real.exp_pos _).le
  have p2 := mul_le_mul dg F0 (abs_nonneg _) (by dsimp [G]; positivity)
  have eqn : F k-ref*F 0 = F k-Z k+((Z k-g k*Z 0)+(g k*(Z 0-F 0)+(g k-ref)*F 0)) := by ring
  have small' := (le_div_iff₀ hH).mp (hcap.trans (min_le_right _ _))
  change |F k-ref*F 0| ≤ η
  rw [eqn]
  dsimp [H] at small'
  linarith only [a1,a2,a3,p1,p2,near,err.trans ec,small',ht]
end EoS.R3.Action

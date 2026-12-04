module
public import EoS.R5ConePrefixPosition
public import EoS.R5ConeRoughStep

/-! Goal: continue past the last controlled iterate using its action cap.
Progress: prior-prefix control, output localization and nonvanishing.
Next: close the cap with the two-step action estimate. -/
@[expose] public section
noncomputable section
namespace EoS.R5.Cone.Confinement
open Flat (Vec Pt)
open Set
variable {m q : ℕ}

def PhaseBox (D : Data m q) (K : Set (Vec m)) (A δ : ℝ) (p : Pt m q) : Prop :=
  p.1∈K ∧ ‖p.2‖≤A*δ ∧ |D.flat.s p.1-2|≤A*δ ∧
    1/A ≤ Flat.amplitude D.flat (δ^2) p / δ

/-- Fix the physical action cap before choosing any local-law constants.
The last controlled point need only satisfy that cap; the next point is
then certified in the same box before its action is used. -/
theorem continue_from_cap {mode : FiberBound} (D : Data m q) (adm : AdmissibleFor mode D.flat D.remainder)
    {K : Set (Vec m)} (hk : IsCompact K) (sub : K ⊆ regular D) {r T : ℝ} {Y : ℝ → Vec m}
    (hr : 0<r) (hT : 0≤T) (flow : Flow D T Y)
    (tube : ∀ t∈Icc 0 T, ∀ y, ‖y-Y t‖≤r → y∈K) {B : ℝ} (hB : 0≤B) (Q : ℝ) :
    ∃ A μ : ℝ, 1≤A ∧ 0<μ ∧ ∀ δ (p : Pt m q), 0<δ → δ≤μ →
      ‖Flat.perp D.flat p.1 p.2‖≤B*δ^2 →
      (p.1∈K → 0<Flat.amplitude D.flat (δ^2) p → action D (δ^2) p≤Q → PhaseBox D K A δ p) ∧
      (∀ k : ℕ, (k+1:ℕ)*δ^2≤T → ‖p.1-Y 0‖≤B*δ →
        let z (j : ℕ) := (step D (δ^2))^[j] p
        (∀ j≤k, PhaseBox D K A δ (z j)) → action D (δ^2) (z k)≤Q →
        PhaseBox D K A δ (z (k+1))) := by
  obtain ⟨H,hH,conf⟩ := sublevel_box D hk sub Q
  let A := 4*(H+1)
  have hp : 0<H := by linarith
  have ap : 1≤A := by dsimp [A]; linarith
  have A0 : 0≤A := by linarith
  have safe : K ⊆ D.flat.openSet := fun y hy => (sub hy).1
  obtain ⟨S,u,bs,hS,hu,stable⟩ := actual_stable_prefix D adm hk safe (B:=B) A0
  let R := max A S
  have ar : A≤R := le_max_left ..
  obtain ⟨C,c,hC,hc,motion⟩ := rough_displacement D adm hk safe (A0.trans ar)
  obtain ⟨F,hF,gap⟩ := amplitude_norm D.flat hk safe
  obtain ⟨J,lip,_,_,_⟩ := Covariance.coefficient_bounds D hk safe
  obtain ⟨V,_,_,speed,_⟩ := Covariance.flow_bounds D hT flow
  obtain ⟨X,x,hX,hx,position⟩ := Position.prefix_position D adm hk sub hT flow
    (fun t ht => tube t ht _ (by simpa using hr.le)) A0 hB
  let G := 1+2*(F+S)+C+(J:ℝ)*C+X+(V:ℝ)
  have jp : 0≤(J:ℝ)*C := mul_nonneg J.coe_nonneg hC.le
  have gp : 0<G := by dsimp [G]; linarith [V.coe_nonneg]
  have ug : F+S≤G ∧ C≤G ∧ (J:ℝ)*C≤G ∧ C+X+(V:ℝ)≤G ∧ 2*(F+S)+C≤G := by
    dsimp [G]; split_ands <;> linarith [V.coe_nonneg]
  let μ := min 1 (min u (min c (min x (min (1/G) (min (r/G) (1/(2*H*G)))))))
  refine ⟨A,μ,ap,by dsimp [μ]; positivity,?_⟩
  intro δ p hd small entry
  obtain ⟨d1,du,dc,dx,dG,dr,dl⟩ := le_min_iff.mp small |>.imp_right le_min_iff.mp
    |>.imp_right (And.imp_right le_min_iff.mp)
    |>.imp_right (And.imp_right (And.imp_right le_min_iff.mp))
    |>.imp_right (And.imp_right (And.imp_right (And.imp_right le_min_iff.mp)))
    |>.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right le_min_iff.mp))))
  have g1 := (le_div_iff₀ gp).mp dG
  have gr := (le_div_iff₀ gp).mp dr
  have glow := (le_div_iff₀ (mul_pos (by positivity) gp)).mp dl
  have sq := sq_pos_of_pos hd
  have d2 : δ^2≤δ := by nlinarith only [mul_le_mul_of_nonneg_left d1 hd.le]
  have cap (z : Pt m q) (hy : z.1∈K) (nz : 0<Flat.amplitude D.flat (δ^2) z)
      (hq : action D (δ^2) z≤Q) (st : ‖Flat.perp D.flat z.1 z.2‖ ≤ S*δ^2) :
      ‖z.2‖≤(H+1)*δ ∧ |D.flat.s z.1-2|≤H*δ ∧ 1/H*δ≤Flat.amplitude D.flat (δ^2) z := by
    obtain ⟨lo,up,sh⟩ := conf _ z sq hy nz hq
    simp only [ampPhase,sharpPhase,Real.sqrt_sq hd.le,abs_div,abs_of_pos hd] at lo up sh
    have e := (abs_le.mp (gap (δ^2) z.1 z.2 sq.le hy)).1
    have a1 := (div_le_iff₀ hd).mp up
    have a2 := (le_div_iff₀ hd).mp lo
    have b := mul_le_mul_of_nonneg_right ug.1 hd.le
    have gain : (F+S)*δ≤1 := by linarith only [b,g1]
    refine ⟨?_,(div_le_iff₀ hd).mp sh,a2⟩
    nlinarith only [e,a1,st,mul_le_mul_of_nonneg_right gain hd.le]
  constructor
  · intro hy nz hq
    obtain ⟨b₁,b₂,b₃⟩ := cap p hy nz hq (entry.trans (mul_le_mul_of_nonneg_right bs sq.le))
    refine ⟨hy,b₁.trans (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hd.le),
      b₂.trans (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hd.le),?_⟩
    apply (one_div_le_one_div_of_le hp (by dsimp [A]; linarith)).trans
    apply (le_div_iff₀ hd).mpr
    linarith only [b₃]
  · intro k endTime start z path hq
    let time (j : ℕ) := (j:ℝ)*δ^2
    have t1 : time (k+1)=time k+δ^2 := by simp [time,add_mul]
    have kt : time k∈Icc 0 T := ⟨by dsimp [time]; positivity,by change time (k+1)≤T at endTime; rw [t1] at endTime; linarith⟩
    have nt : time (k+1)∈Icc 0 T := ⟨by dsimp [time]; positivity,endTime⟩
    have pk := path k le_rfl
    have nz : 0<Flat.amplitude D.flat (δ^2) (z k) :=
      (div_pos_iff_of_pos_right hd).mp ((one_div_pos.mpr (by linarith : 0<A)).trans_le pk.2.2.2)
    have st (j : ℕ) (hj : j≤k+1) : ‖Flat.perp D.flat (z j).1 (z j).2‖≤S*δ^2 :=
      stable δ p j hd.le du entry (fun i hi => ⟨(path i (by omega)).1,(path i (by omega)).2.1⟩)
    obtain ⟨b₁,b₂,b₃⟩ := cap (z k) pk.1 nz hq (st k (by omega))
    have step := motion δ (z k).1 (z k).2 hd dc pk.1
      (pk.2.1.trans (mul_le_mul_of_nonneg_right ar hd.le))
      ((st k (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_right ..) sq.le))
      (pk.2.2.1.trans (mul_le_mul_of_nonneg_right ar hd.le))
    have up : z (k+1) = Cone.step D (δ^2) (z k) := Function.iterate_succ_apply' ..
    change ‖(Cone.step D (δ^2) (z k)).1-(z k).1‖≤_ ∧ _ at step
    rw [←up] at step
    obtain ⟨by',bw⟩ := step
    have track := position δ p k hd dx kt.2 start entry
      (fun j hj => ⟨(path j hj).1,(path j hj).2.1,(path j hj).2.2.1⟩)
    change ‖(z k).1-Y (time k)‖≤_ at track
    have ref := speed.norm_sub_le nt kt
    rw [t1,add_sub_cancel_left,Real.norm_eq_abs,abs_of_nonneg sq.le] at ref
    have nextK : (z (k+1)).1∈K := by
      apply tube _ nt
      have g := norm_sub_le_norm_sub_add_norm_sub (z (k+1)).1 (z k).1 (Y (time (k+1)))
      have f := norm_sub_le_norm_sub_add_norm_sub (z k).1 (Y (time k)) (Y (time (k+1)))
      rw [norm_sub_rev (Y (time k))] at f
      have re : ‖Y (time (k+1))-Y (time k)‖≤(V:ℝ)*δ^2 := by rwa [t1]
      nlinarith only [g,f,track,re,by',gr,mul_le_mul_of_nonneg_right ug.2.2.2.1 hd.le,
        mul_le_mul_of_nonneg_left d2 hC.le,mul_le_mul_of_nonneg_left d2 V.coe_nonneg]
    have ds := (lip.norm_sub_le nextK pk.1).trans (mul_le_mul_of_nonneg_left by' J.coe_nonneg)
    rw [Real.norm_eq_abs] at ds
    have act (j : ℕ) (hj : j≤k+1) (mem : (z j).1∈K) :
        |Flat.amplitude D.flat (δ^2) (z j)-‖(z j).2‖|≤(F+S)*δ^2 :=
      (gap _ _ _ sq.le mem).trans ((add_le_add le_rfl (st j hj)).trans_eq (by ring))
    have g₁ := abs_le.mp (act k (by omega) pk.1)
    have g₂ := abs_le.mp (act (k+1) le_rfl nextK)
    have inc := abs_le.mp bw
    refine ⟨nextK,?_,?_,?_⟩
    · nlinarith only [inc.2,b₁,mul_le_mul_of_nonneg_right
        (show C*δ≤1 by nlinarith only [g1,mul_le_mul_of_nonneg_right ug.2.1 hd.le]) hd.le,
        mul_nonneg (by dsimp [A]; linarith : 0≤A-(H+2)) hd.le]
    · have h := abs_sub_le (D.flat.s (z (k+1)).1) (D.flat.s (z k).1) 2
      nlinarith only [h,ds,b₂,mul_le_mul_of_nonneg_right
        (show ((J:ℝ)*C)*δ≤1 by nlinarith only [g1,mul_le_mul_of_nonneg_right ug.2.2.1 hd.le]) hd.le,
        mul_nonneg (by dsimp [A]; linarith : 0≤A-(H+1)) hd.le]
    · have smallErr : (2*(F+S)+C)*δ ≤ 1/(2*H) := by
        apply LE.le.trans (mul_le_mul_of_nonneg_right ug.2.2.2.2 hd.le)
        apply (le_div_iff₀ (by positivity : 0<2*H)).mpr
        linarith only [glow]
      have inv : 1/(2*H)+1/(2*H)=1/H := by field_simp; norm_num
      apply (one_div_le_one_div_of_le (by positivity : 0<2*H) (by dsimp [A]; linarith)).trans
      apply (le_div_iff₀ hd).mpr
      nlinarith only [inc.1,g₁.2,g₂.1,b₃,mul_le_mul_of_nonneg_right smallErr hd.le,
        congrArg (·*δ) inv]

#print axioms continue_from_cap
end EoS.R5.Cone.Confinement

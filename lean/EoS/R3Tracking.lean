module

public import EoS.R3Geometry
public import EoS.R3Envelope
public import EoS.R3Transport

@[expose] public section
noncomputable section
namespace EoS.R3
open EoS.Sliding (Point)

def mapOrbit (F : (ℝ → ℝ) → ℝ → Point → Point) (A : ℝ → ℝ) (ε x : ℝ) : ℕ → Point
  | 0 => ⟨x,0,0⟩
  | k+1 => F A ε (mapOrbit F A ε x k)

def LocalFor (F : (ℝ → ℝ) → ℝ → Point → Point) : Prop := ∀ A, Good A → ∀ T : ℝ, 0 ≤ T → ∀ η : ℝ, 0 < η →
  ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/16 ∧ ∀ ε : ℝ, 0 < ε → ∀ p : Point,
  p.x ≠ 0 → |p.r| ≤ ρ → |p.x| ≤ ρ → ε ≤ ρ^2 → -(1/4) ≤ p.z → p.z ≤ T+1/4 →
  power A ε (F A ε p) ≤ power A ε p + η*(ε+p.x^2)*(ε+p.x^2+p.r^2)

def TransportFor (F : (ℝ → ℝ) → ℝ → Point → Point) : Prop := ∀ {A : ℝ → ℝ}, Good A → ∀ {ε S : ℝ}, 0 < ε → 4 ≤ S → ∀
    (p : Point), p.x ≠ 0 → |p.r| ≤ 1/32 → |p.x| ≤ 1/32 →
    0 ≤ 1+p.z → 1+p.z ≤ S → ε*S ≤ 1/64 →
    let n := F A ε p
    n.x ≠ 0 ∧ |n.r| ≤ 1/8 ∧
    ε+p.x^2 ≤ (1+16*S)*ε - 8*(n.r-p.r) ∧
    |n.z-p.z-ε| ≤ |p.r| *(S+4)*(ε+p.x^2)

def TracksMap (F : (ℝ → ℝ) → ℝ → Point → Point) : Prop := ∀ A, Good A → ∀ T : ℝ, 0 ≤ T →
  ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x₀ : ℝ, 0 < ε → 0 ≤ E →
    |x₀| = Real.sqrt ε * Real.exp (-E) → ε*(1+E) ≤ μ →
    ∀ k : ℕ, (k:ℝ)*ε ≤ T →
      |(mapOrbit F A ε x₀ k).r| + |(mapOrbit F A ε x₀ k).z-(k:ℝ)*ε| ≤
        trackingConstant T * Real.sqrt (ε*(1+E))

def TracksWithBudget (F : (ℝ → ℝ) → ℝ → Point → Point) : Prop := ∀ A, Good A → ∀ T : ℝ, 0 ≤ T →
  ∃ μ : ℝ, 0 < μ ∧ ∀ ε E x₀ : ℝ, 0 < ε → 0 ≤ E →
    |x₀| = Real.sqrt ε * Real.exp (-E) → ε*(1+E) ≤ μ →
    ∀ k : ℕ, (k:ℝ)*ε ≤ T →
      let p := mapOrbit F A ε x₀ k
      (|p.r| + |p.z-(k:ℝ)*ε| ≤ trackingConstant T * Real.sqrt (ε*(1+E))) ∧
      p.x ≠ 0 ∧ ε+p.x^2+p.r^2 ≤ 1024*(T+4)^2*(ε*(1+E)) ∧
      power A ε p ≤ 2*(ε*(1+E)) ∧ |p.z-(k:ℝ)*ε| ≤ 1/4

theorem tracking_map_budget (F : (ℝ → ℝ) → ℝ → Point → Point) (localBound : LocalFor F)
    (trans : TransportFor F) : TracksWithBudget F := by
  intro A hA T hT
  let S := T+4
  let H := 1024*S^2
  let K := (1+16*S)*T+8
  have hs : 4 ≤ S := by dsimp [S]; linarith
  have hh : 1 ≤ H := by dsimp [H]; nlinarith [sq_nonneg (S-4)]
  have hkpos : 8 ≤ K := by dsimp [K]; nlinarith only [mul_nonneg (show 0 ≤ 1+16*S by linarith) hT]
  obtain ⟨ρ,hρ,_,hloc⟩ := localBound A hA T hT (1/(H*K)) (by positivity)
  let d := min ρ (min (1/32) (1/(4*(S+4)*K)))
  have hd : 0 < d := lt_min hρ (lt_min (by norm_num) (by positivity))
  have hdρ : d ≤ ρ := min_le_left _ _
  have hd32 : d ≤ 1/32 := (min_le_right _ _).trans (min_le_left _ _)
  have hdK : d ≤ 1/(4*(S+4)*K) := (min_le_right _ _).trans (min_le_right _ _)
  let μ := min (d^2/H) (1/(64*S))
  refine ⟨μ, lt_min (by positivity) (by positivity), ?_⟩
  intro ε E x he hE hseed hsmall
  let L := ε*(1+E)
  let D := Real.sqrt (H*L)
  have hel : ε ≤ L := by dsimp [L]; nlinarith [mul_nonneg he.le hE]
  have hl : 0 < L := he.trans_le hel
  have hd2 : D^2 = H*L := Real.sq_sqrt (by positivity)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD : D ≤ d := by
    have := (le_div_iff₀ (show 0 < H by linarith)).mp (hsmall.trans (min_le_left _ _))
    exact Real.sqrt_le_iff.mpr ⟨hd.le,by linarith⟩
  have her : ε ≤ ρ^2 := by
    have hz := mul_self_le_mul_self hD0 (hD.trans hdρ)
    nlinarith only [hz,hd2,hel,mul_nonneg (show 0 ≤ H-1 by linarith) hl.le]
  have hεS : ε*S ≤ 1/64 := by
    have hz := (le_div_iff₀ (show 0 < 64*S by linarith)).mp
      (hel.trans (hsmall.trans (min_le_right _ _)))
    linarith
  have hTube : D*(S+4)*K ≤ 1/4 := by
    have hz := (le_div_iff₀ (show 0 < 4*(S+4)*K by positivity)).mp (hD.trans hdK)
    linarith
  let o := mapOrbit F A ε x
  let f (k : ℕ) := (1+16*S)*(k:ℝ)*ε-8*(o k).r
  have cost : 0 ≤ D*(S+4) := by positivity
  have hHK : H*K ≠ 0 := by positivity
  have energy {k : ℕ} (h : (k:ℝ)*ε ≤ T) (hr : |(o k).r| ≤ 1/8)
      (hz : |(o k).z-(k:ℝ)*ε| ≤ 1/4) (hn : (o k).x ≠ 0)
      (hp : power A ε (o k) ≤ L+(1/(H*K))*(H*L)*(f k)) :
      ε+(o k).x^2+(o k).r^2 ≤ H*L := by
    have htime : 0 ≤ (k:ℝ)*ε := by positivity
    have hf : f k ≤ K := by
      have hh' := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+16*S by linarith)
      dsimp [f,K]; linarith [(abs_le.mp hr).1]
    have hbound := mul_le_mul_of_nonneg_left hf (show 0 ≤ (1/(H*K))*(H*L) by positivity)
    have hcan : (1/(H*K))*(H*L)*K=L := by field_simp
    rw [hcan] at hbound
    have hp' : power A ε (o k) ≤ 2*L := by linarith
    have hc := coercive hA he hs (o k) hn hr (by linarith [(abs_le.mp hz).1])
      (show 1+(o k).z ≤ S by dsimp [S]; linarith [(abs_le.mp hz).2])
    have hh' := mul_le_mul_of_nonneg_left (add_le_add hp' (mul_le_mul_of_nonneg_left hel
      (show 0 ≤ 10*S by linarith))) (show 0 ≤ 32*S by linarith)
    refine hc.trans (hh'.trans ?_)
    dsimp [H]
    have aux : 32*S*(2+10*S) ≤ 1024*S^2 := by nlinarith [mul_nonneg (show 0 ≤ S-1 by linarith) (show 0 ≤ S by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right aux hl.le]
  have absD {X R : ℝ} (hu : ε+X^2+R^2 ≤ H*L) : |X| ≤ D ∧ |R| ≤ D := by
    constructor <;> apply abs_le.mpr <;> apply (abs_le_of_sq_le_sq' _ hD0) <;> nlinarith only [hu,hd2,he.le,sq_nonneg X,sq_nonneg R]
  obtain ⟨hx0, hp0⟩ := start_energy (A:=A) he hE hseed
  have claim (k : ℕ) (h : (k:ℝ)*ε ≤ T) :
      (o k).x ≠ 0 ∧ |(o k).r| ≤ D ∧ |(o k).x| ≤ D ∧
      ε+(o k).x^2+(o k).r^2 ≤ H*L ∧
      |(o k).z-(k:ℝ)*ε| ≤ D*(S+4)*f k ∧ f k ≤ K ∧
      power A ε (o k) ≤ L+(1/(H*K))*(H*L)*f k := by
    induction k with
    | zero =>
      have hf : f 0 = 0 := by simp [f,o,mapOrbit]
      have hp : power A ε (o 0) ≤ L+(1/(H*K))*(H*L)*f 0 := by simpa [hf,o,mapOrbit,L] using hp0
      have hu := energy h (by simp [o,mapOrbit]) (by simp [o,mapOrbit]) hx0 hp
      exact ⟨hx0,(absD hu).2,(absD hu).1,hu,by simp [o,mapOrbit,hf],by linarith,hp⟩
    | succ k ih =>
      have ht : (k:ℝ)*ε ≤ T := by rw [Nat.cast_succ,add_mul] at h; linarith
      obtain ⟨hn,hr,hx,hu,hz,hf,hp⟩ := ih ht
      have hdev := hz.trans ((mul_le_mul_of_nonneg_left hf cost).trans hTube)
      have ht0 : 0 ≤ (k:ℝ)*ε := by positivity
      have hb : -(1/4) ≤ (o k).z := by linarith [(abs_le.mp hdev).1]
      have hbS : (o k).z ≤ T+1/4 := by linarith [(abs_le.mp hdev).2]
      have step : o (k+1) = F A ε (o k) := rfl
      obtain ⟨hn',hr',hstep,hzstep⟩ := trans hA he hs (o k) hn
        (hr.trans (hD.trans hd32)) (hx.trans (hD.trans hd32)) (by linarith)
        (by dsimp [S]; linarith) hεS
      rw [← step] at hn' hr' hstep hzstep
      have hff : ε+(o k).x^2 ≤ f (k+1)-f k := by
        dsimp [f]; rw [Nat.cast_succ]; linarith only [hstep]
      have hf' : f (k+1) ≤ K := by
        have aux := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+16*S by linarith)
        dsimp [f,K]; linarith [(abs_le.mp hr').1]
      have hz' : |(o (k+1)).z-((k+1:ℕ):ℝ)*ε| ≤ D*(S+4)*f (k+1) := by
        rw [show (o (k+1)).z-((k+1:ℕ):ℝ)*ε =
          ((o k).z-(k:ℝ)*ε)+((o (k+1)).z-(o k).z-ε) by rw [Nat.cast_succ]; ring]
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr
          (show 0 ≤ S+4 by linarith)) (show 0 ≤ ε+(o k).x^2 by positivity)
        linarith only [abs_add_le ((o k).z-(k:ℝ)*ε) ((o (k+1)).z-(o k).z-ε),hz,hzstep,h1,
          mul_le_mul_of_nonneg_left hff cost]
      have hpow := hloc ε he (o k) hn (hr.trans (hD.trans hdρ)) (hx.trans (hD.trans hdρ)) her hb hbS
      rw [← step] at hpow
      have hp' : power A ε (o (k+1)) ≤ L+(1/(H*K))*(H*L)*f (k+1) := by
        have h1 := mul_le_mul_of_nonneg_left hu
          (show 0 ≤ 1/(H*K)*(ε+(o k).x^2) by positivity)
        have h2 := mul_le_mul_of_nonneg_left hff
          (show 0 ≤ 1/(H*K)*(H*L) by positivity)
        linarith only [hpow,hp,h1,h2]
      have hu' := energy h hr' (hz'.trans ((mul_le_mul_of_nonneg_left hf' cost).trans hTube)) hn' hp'
      exact ⟨hn',(absD hu').2,(absD hu').1,hu',hz',hf',hp'⟩
  intro k hk
  obtain ⟨hn,hr,_,hu,hz,hf,hp⟩ := claim k hk
  refine ⟨?_,hn,hu,?_, hz.trans ((mul_le_mul_of_nonneg_left hf cost).trans hTube)⟩
  swap
  · have hb := mul_le_mul_of_nonneg_left hf (show 0 ≤ (1/(H*K))*(H*L) by positivity)
    have hcan : (1/(H*K))*(H*L)*K=L := by field_simp
    rw [hcan] at hb
    change power A ε (o k) ≤ 2*L
    linarith
  have htotal := add_le_add hr (hz.trans (mul_le_mul_of_nonneg_left hf cost))
  have hDform : D = (32*S)*Real.sqrt L := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [mul_pow,Real.sq_sqrt hl.le]
    dsimp [H]; ring
  rw [hDform] at htotal
  refine htotal.trans ?_
  have hmult : 32*S*(1+(S+4)*K) ≤ trackingConstant T := by
    dsimp [S,K,trackingConstant]
    ring_nf
    nlinarith only [hT, sq_nonneg T, pow_nonneg hT 3, pow_nonneg hT 4, pow_nonneg hT 5]
  change _ ≤ trackingConstant T * Real.sqrt L
  nlinarith only [mul_le_mul_of_nonneg_right hmult (Real.sqrt_nonneg L)]

theorem tracking_map (F : (ℝ → ℝ) → ℝ → Point → Point) (localBound : LocalFor F)
    (trans : TransportFor F) : TracksMap F := by
  intro A hA T hT
  obtain ⟨μ,hμ,bound⟩ := tracking_map_budget F localBound trans A hA T hT
  exact ⟨μ,hμ,fun ε E x he hE hseed hsmall k hk => (bound ε E x he hE hseed hsmall k hk).1⟩

theorem map_eq_orbit {A : ℝ → ℝ} (hA : Good A) (ε x : ℝ) (j : ℕ) :
    mapOrbit next A ε x j = orbit A ε x j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [orbit,mapOrbit,ih,gd_eq_next hA]

theorem tracking_of_local (localBound : LocalEstimate) : TrackingStatement := by
  intro A hA T hT
  obtain ⟨μ,hμ,bound⟩ := tracking_map next localBound transport A hA T hT
  refine ⟨μ,hμ,?_⟩
  intro ε E x he hE hseed hsmall k hk
  rw [← map_eq_orbit hA]
  exact bound ε E x he hE hseed hsmall k hk

end EoS.R3

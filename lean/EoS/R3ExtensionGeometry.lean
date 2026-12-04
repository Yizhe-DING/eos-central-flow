module

public import EoS.R3ExtensionGeometryStatement
public import EoS.R3Geometry

@[expose] public section
noncomputable section
namespace EoS.R3.Extension
open Filter Set Topology

private theorem zero_at_origin {δ : ℝ} (hd : 0 < δ) {f : ℝ → ℝ} (hc : Continuous f)
    (H : ∀ x : ℝ, x ≠ 0 → |x| < δ → f x = 0) : f 0 = 0 := by
  have E : f =ᶠ[𝓝[>] (0:ℝ)] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_abs.continuousAt.eventually_lt_const (by simpa using hd : |(0:ℝ)| < δ))] with x hx hδ
    exact H x (ne_of_gt hx) hδ
  exact tendsto_nhds_unique (hc.continuousAt.continuousWithinAt : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (tendsto_const_nhds.congr' E.symm)

private theorem jets {A : ℝ → ℝ} (D : Data A) (r z : ℝ) (hr : |r| < D.radius) :
    D.s r z = sharp A r z ∧ D.φ r z = 0 ∧
    ∀ x : ℝ, |x| < D.radius → D.ψ x r z = x*D.b x := by
  have hp : Continuous (fun x => D.ψ x r z) :=
    D.smoothQuartic.continuous.comp (show Continuous (fun x : ℝ => ((x,r),z)) by fun_prop)
  have hc := D.smoothB.continuous
  let f (x : ℝ) := D.s r z/2+D.φ r z*x+x^2*D.ψ x r z-sharp A r z/2-x^3*D.b x
  have fz (x : ℝ) (hn : x ≠ 0) (hx : |x| < D.radius) : f x = 0 := by
    have h : f x*x^2=0 := by dsimp [f]; linear_combination D.form x r z hx hr
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hn)
  have s0 := zero_at_origin D.positive (show Continuous f by dsimp [f]; fun_prop) fz
  simp only [f,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),mul_zero,zero_mul,add_zero,sub_zero] at s0
  have ss : D.s r z = sharp A r z := by linarith
  let g (x : ℝ) := D.φ r z + x*D.ψ x r z-x^2*D.b x
  have gz (x : ℝ) (hn : x ≠ 0) (hx : |x| < D.radius) : g x = 0 := by
    have h := fz x hn hx
    dsimp [f] at h; rw [ss] at h
    have h' : g x*x=0 := by dsimp [g]; linear_combination h
    exact (mul_eq_zero.mp h').resolve_right hn
  have φ0 := zero_at_origin D.positive (show Continuous g by dsimp [g]; fun_prop) gz
  simp [g] at φ0
  let q (x : ℝ) := D.ψ x r z-x*D.b x
  have qz (x : ℝ) (hn : x ≠ 0) (hx : |x| < D.radius) : q x = 0 := by
    have h := gz x hn hx
    dsimp [g] at h; rw [φ0] at h
    have h' : q x*x=0 := by dsimp [q]; linear_combination h
    exact (mul_eq_zero.mp h').resolve_right hn
  refine ⟨ss,φ0,fun x hx => sub_eq_zero.mp ?_⟩
  by_cases hn : x = 0
  · subst x; exact zero_at_origin D.positive (show Continuous q by dsimp [q]; fun_prop) qz
  · exact qz _ hn hx

theorem extension_geometry : ExtensionGeometryStatement := by
  intro A hA D
  refine ⟨jets D,?_,?_⟩
  · intro r z hr
    have h := lt_min_iff.mp hr
    have same : (fun v => D.s v z) =ᶠ[𝓝 r] (fun v => sharp A v z) := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt_const h.1] with v hv
      exact (jets D v z hv).1
    rw [same.deriv_eq]
    have df := (hasDerivAt_id r).const_mul (A z)
    have H := ((df.const_add 2).add (df.pow 2)).deriv
    change deriv (fun v => sharp A v z) r = _ at H
    rw [H]; simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,id_eq,mul_one]
    have ha := hA.2 z
    have har : |A z*r| ≤ 1/4 := by
      rw [abs_mul,abs_of_pos (show 0<A z by linarith [ha.1])]
      exact (mul_le_mul ha.2.1 h.2.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
    nlinarith only [mul_pos (show 0<A z by linarith [ha.1])
      (show 0<1+2*(A z*r) by linarith [(abs_le.mp har).1])]
  · intro z hz
    have h0 : |(0:ℝ)| < D.radius := by simpa using D.positive
    have hs : (fun v => D.s v z) =ᶠ[𝓝 0] (fun v => sharp A v z) := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt_const h0] with v hv
      exact (jets D v z hv).1
    have hh : (fun v => D.h v z) =ᶠ[𝓝 0] (fun v => tilt A v z) := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt_const h0] with v hv
      exact D.tiltForm _ _ hv
    have ht : D.s 0 = sharp A 0 := funext (fun z => (jets D 0 z h0).1)
    have hg : D.h 0 = tilt A 0 := funext (fun z => D.tiltForm 0 z h0)
    dsimp only
    rw [hs.deriv_eq,hh.deriv_eq,ht,hg]
    obtain ⟨ce,de,_,nr,tan⟩ := central_coefficients hA z hz
    refine ⟨by simp [sharp],?_,de,nr,tan⟩
    rw [ce]
    have hp : 0 < A z := by linarith [(hA.2 z).1]
    nlinarith only [mul_pos (sq_pos_of_pos hp) (show 0 < 1+z by linarith)]

#print axioms extension_geometry
end EoS.R3.Extension

module

public import EoS.R4ActionTaylor
@[expose] public section
noncomputable section
namespace EoS.R4.Action

open Set Filter
open scoped Topology ContDiff

/-- Value, velocity, and acceleration of a scalar germ at time zero. -/
structure Jet2 (f : ℝ → ℝ) (v d e : ℝ) : Prop where
  val0 : f 0 = v
  near0 : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ f t
  first : HasDerivAt f d 0
  second : HasDerivAt (deriv f) e 0

namespace Jet2
variable {f g : ℝ → ℝ} {a b c u v w : ℝ}

theorem time : Jet2 id 0 1 0 :=
  ⟨rfl,.of_forall fun _ => differentiableAt_id,hasDerivAt_id _,by simpa using hasDerivAt_const (0:ℝ) (1:ℝ)⟩

theorem const (a : ℝ) : Jet2 (fun _ => a) a 0 0 :=
  ⟨rfl,.of_forall fun _ => differentiableAt_const _,hasDerivAt_const _ _,by simpa using hasDerivAt_const (0:ℝ) (0:ℝ)⟩

theorem add (h : Jet2 f a b c) (k : Jet2 g u v w) : Jet2 (fun t => f t+g t) (a+u) (b+v) (c+w) := by
  refine ⟨by rw [h.val0,k.val0],h.near0.mp (k.near0.mono fun _ hk hf => hf.add hk),h.first.add k.first,?_⟩
  apply (h.second.add k.second).congr_of_eventuallyEq
  filter_upwards [h.near0,k.near0] with t hf hg
  exact deriv_add hf hg

theorem sub (h : Jet2 f a b c) (k : Jet2 g u v w) : Jet2 (fun t => f t-g t) (a-u) (b-v) (c-w) := by
  refine ⟨by rw [h.val0,k.val0],h.near0.mp (k.near0.mono fun _ hk hf => hf.sub hk),h.first.sub k.first,?_⟩
  apply (h.second.sub k.second).congr_of_eventuallyEq
  filter_upwards [h.near0,k.near0] with t hf hg
  exact deriv_sub hf hg

theorem mul (h : Jet2 f a b c) (k : Jet2 g u v w) :
    Jet2 (fun t => f t*g t) (a*u) (b*u+a*v) (c*u+2*b*v+a*w) := by
  refine ⟨by rw [h.val0,k.val0],h.near0.mp (k.near0.mono fun _ hk hf => hf.mul hk),?_,?_⟩
  · convert h.first.mul k.first using 1; rw [h.val0,k.val0]
  · have hh := (h.second.mul k.first).add (h.first.mul k.second)
    rw [k.val0,h.val0,h.first.deriv,k.first.deriv] at hh
    rw [show c*u+2*b*v+a*w=c*u+b*v+(b*v+a*w) by ring]
    apply hh.congr_of_eventuallyEq
    filter_upwards [h.near0,k.near0] with t hf hg
    exact deriv_mul hf hg

theorem neg (h : Jet2 f a b c) : Jet2 (fun t => -f t) (-a) (-b) (-c) := by
  simpa only [zero_sub] using (const 0).sub h

theorem sq (h : Jet2 f a b c) : Jet2 (fun t => (f t)^2) (a^2) (2*a*b) (2*(b^2+a*c)) := by
  convert h.mul h using 1 <;> first | funext t; ring | ring

theorem log (h : Jet2 f a b c) (ha : a ≠ 0) :
    Jet2 (fun t => Real.log (f t)) (Real.log a) (b/a) (c/a-(b/a)^2) := by
  have hn := h.first.continuousAt.eventually_ne (h.val0 ▸ ha)
  refine ⟨by rw [h.val0],?_,?_,?_⟩
  · filter_upwards [h.near0,hn] with t hf ht using hf.log ht
  · simpa only [h.val0] using h.first.log (h.val0 ▸ ha)
  · have hh := h.second.div h.first (h.val0 ▸ ha)
    rw [h.val0,h.first.deriv] at hh
    rw [show c/a-(b/a)^2=(c*a-b*b)/a^2 by field_simp]
    apply hh.congr_of_eventuallyEq
    filter_upwards [h.near0,hn] with t hf ht using (hf.hasDerivAt.log ht).deriv

theorem exp (h : Jet2 f a b c) :
    Jet2 (fun t => Real.exp (f t)) (Real.exp a) (Real.exp a*b) (Real.exp a*(b^2+c)) := by
  refine ⟨by rw [h.val0],h.near0.mono (fun _ hf => hf.exp),by simpa [h.val0] using h.first.exp,?_⟩
  have hh := h.first.exp.mul h.second
  rw [h.val0,h.first.deriv] at hh
  rw [show Real.exp a*(b^2+c)=(Real.exp a*b)*b+Real.exp a*c by ring]
  apply hh.congr_of_eventuallyEq
  filter_upwards [h.near0] with t hf using hf.hasDerivAt.exp.deriv

theorem of_smooth {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) {d : ℝ} (hd : HasDerivAt f d 0) :
    ∃ e, Jet2 f (f 0) d e := by
  obtain ⟨u,hu,hs⟩ := hf.contDiffOn (m:=2) (by norm_num) (by simp)
  have hd' : ContDiffAt ℝ 1 (deriv f) 0 := hf.derivWithin (by simp)
  refine ⟨_,rfl,?_,hd,(hd'.differentiableAt (by simp)).hasDerivAt⟩
  filter_upwards [eventually_mem_nhds_iff.mpr hu] with t ht using (hs.contDiffAt ht).differentiableAt (by norm_num)

end Jet2
end EoS.R4.Action

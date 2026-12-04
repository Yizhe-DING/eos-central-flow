module

public import EoS.R4Exit

@[expose] public section
noncomputable section
namespace EoS.R4.Exit

def BandEndpoints : Prop := ∀ N R : ℝ, 1≤N → 0<R → R≤1/10000 →
  ∃ C μ : ℝ, 0<C ∧ 0<μ ∧ ∀ ε : ℝ, 0<ε → ε≤μ →
  ∀ n : ℕ, FirstExit ε (n+1) → ∃ i j : ℕ, i≤j ∧ j≤n ∧
  (i:ℝ)*ε≤C ∧ ((n:ℝ)-(j:ℝ))*ε≤65536*Real.log ((100/R)*(1+(n:ℝ)*ε)) ∧
  N*ε≤en ε (q ε i) (y ε i) ∧ en ε (q ε i) (y ε i)≤(2*N+1)*ε ∧
  R≤en ε (q ε j) (y ε j) ∧ en ε (q ε j) (y ε j)≤2*R ∧
  ∀ l : ℕ, i≤l → l<j → N*ε≤en ε (q ε l) (y ε l) ∧
    en ε (q ε l) (y ε l)<R ∧ |y ε l|≤1/4 ∧ |y ε (l+1)|≤1/4

end EoS.R4.Exit

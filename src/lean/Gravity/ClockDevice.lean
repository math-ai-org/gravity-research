module
public import Gravity.ClockTarget

/-! Fixed cutoff data and one preparation for both pulses. The test space
can be the finite-dimensional image of a Sobolev ball after filtering. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBoson
open ClockTruncation ClockFock ClockPackets Module Filter Topology Complex
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ : Type} [Fintype σ] [DecidableEq σ]

open SpinWave SpinFourier SpinRows ClockSymbol Set
open scoped Matrix ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {o : ι → Op (ClockPackets.One σ)}

structure Device (σ ι P : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    [TopologicalSpace P] where
  n : ℕ
  positive : 0 < n
  o : ι → Op (ClockPackets.One σ)
  c : ι → ι → ι → ℝ
  self : ∀ i, IsSelfAdjoint (o i)
  law : LieLaw o 1 c
  H : Test ι
  realH : ∀ z, conj (H z) = H z
  K : Set P
  compact : IsCompact K
  C : P → Test ι
  G : P → Test ι
  realC : ∀ a z, conj (C a z) = C a z
  realG : ∀ a z, conj (G a z) = G a z
  continuousG : Continuous G
  X : ℝ → Space ι → Space ι
  start : ∀ z, X 0 z = z
  group : ∀ t s z, X (t+s) z = X t (X s z)
  velocityAtZero : ∀ z, HasDerivAt (fun s => X s z) (velocity (scaled n c) H z) 0
  F : ℝ → P → Test ι
  regular : Continuous (Function.uncurry F)
  pull : ∀ t a z, F t a z = jointSymbol (scaled n c) H (C a) (G a) (X t z)

variable {P : Type} [TopologicalSpace P] (W : Device σ ι P)

theorem pulledReal (t : ℝ) (p : P) (z : Space ι) : conj (W.F t p z) = W.F t p z := by
  rw [W.pull, jointSymbol, add_apply, principalApply _ _ (W.realG p), map_add, W.realC]
  exact congrArg (W.C p (W.X t z) + ·) (conj_eq_iff_re.mpr (realDerivative W.H W.realH _ _))

def signal (u : Family σ) (J : ℕ) (t : ℝ) (p : P) :=
  measured W.o u W.n J W.H (W.C p) (W.G p) t

def width (D : Cov σ) (t : ℝ) (p : P) := model W.o D W.n (W.F t p)

def prepared (u : Family σ) :=
  (∀ᶠ J : ℕ in atTop, ‖u (W.n * J)‖ = 1) ∧
  Tendsto (fun J : ℕ => ‖err (average W.o (W.n * J)) (centerPoint W.o) (u (W.n * J))‖)
    atTop (𝓝 0)

variable [FirstCountableTopology P]

/-- Choose the occupation truncation before J, t and the joint test p.
Only the classical flow and raw one-row data enter from the device. -/
theorem fixed {D : Cov σ} (hp : D.PosSemidef) (hs : Dᵀ = D)
    (purity : D * symplectic σ * D = symplectic σ) (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ u : Family σ, prepared W u ∧ ∀ᶠ J in atTop, ∀ t, |t| ≤ T → ∀ p ∈ W.K,
      |signal W u J t p - width W D t p| < ε := by
  obtain ⟨M,h⟩ := slopeBound W.compact W.regular W.o T
  obtain ⟨v,u,_,a,b,r⟩ := prepare W.self hp hs purity W.n M (half_pos he)
  obtain ⟨e,lim,approx⟩ := replica W.self W.law W.positive W.realH W.compact W.C W.G
    W.continuousG W.X W.start W.group W.velocityAtZero W.regular W.pull a b T
  refine ⟨u, ⟨(copies W.positive).eventually b,
    (concentration W.self a).comp (copies W.positive)⟩, ?_⟩
  filter_upwards [approx, lim.eventually (gt_mem_nhds (half_pos he))] with J hj hj' t ht p hp
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add ((hj t ht p hp).trans_lt hj')
    (r _ (pulledReal W t p) (h t ht p hp))).trans_eq (add_halves ε))

end Gravity.ClockBoson

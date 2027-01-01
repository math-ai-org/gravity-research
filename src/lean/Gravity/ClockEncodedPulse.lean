module
public import Gravity.ClockTangentFlow

/-! The unfiltered row pullback restricted to a physical trajectory.
The terminal datum uses both derivatives of the two physical fields. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockLie
open SpinRows SpinWave SpinFourier ClockSymbol SpinSymbol ClockBoson
open Set Filter Topology
open scoped ComplexConjugate ComplexInnerProductSpace
variable {ι τ : Type} [Fintype ι] [Fintype τ] {c : ι → ι → ι → ℝ}
open SpinChart SpinRealization ClockDecode ClockQuadratureTime
open scoped ContDiff
variable {σ P V : Type} [Fintype σ] [DecidableEq σ] [TopologicalSpace P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  {C : Chart V τ n} {R : Set V} {H : V → ℝ}
  (D : SpinContinuum.Device C R H) (W : Device σ (Fin D.m) P)
  {T : Slab} {Z v : ℝ → V} {Y : V → V} {s : ℝ}

def pulse (Y A B : V → V) (z : V) := A z + commutator B Y z

theorem encoded (p : P) (a : Aligned D W (Z 0))
    (reg : ContDiff ℝ ∞ C.Ψ) (inside : ∀ t ∈ T.closed, ‖encode C (Z t)‖ < 1)
    (live : ∀ t ∈ T.closed, Z t ∈ R)
    (ham : ∀ t ∈ T.closed, ∀ᶠ z in 𝓝 (Z t), hamilton C H Y z)
    (dy : ∀ t ∈ T.closed, DifferentiableAt ℝ Y (Z t))
    (dz : ∀ t ∈ T.closed, HasDerivAt Z (Y (Z t)) t)
    (dv : ∀ t ∈ T.closed, HasDerivAt v (fderiv ℝ Y (Z t) (v t)) t)
    (hs : s ∈ T.closed)
    {A B : V → V} {J G : V → ℝ}
    (rj : Represents C D.o (W.C p) J (Z s))
    (rg : Represents C D.o (W.G p) G (Z s))
    (hj : hamilton C J A (Z s))
    (hg : ∀ᶠ z in 𝓝 (Z s), hamilton C G B z)
    (db : DifferentiableAt ℝ B (Z s))
    (term : v s = pulse Y A B (Z s)) :
    velocity (scaled W.n W.c) (W.F s p) (point (ClockPackets.centerPoint W.o)) =
      fderiv ℝ (embed C D.o) (Z 0) (v 0) := by
  let Q := embed C D.o
  have h (t : ℝ) (ht : t ∈ T.closed) : related Q (gen W) Y (Z t) := by
    rw [gen,a.rows,a.symbol]
    exact induced C D.ho a.law reg (inside t ht) (ham t ht) (D.rep _ (live t ht))
  have q (t : ℝ) (ht : t ∈ T.closed) : ContDiffAt ℝ 2 Q (Z t) :=
    smoothAt C D.o reg (inside t ht)
  have rel (t : ℝ) : Relations (scaled W.n W.c) (Q (Z t)) := relations a.law W.n _
  rw [a.start]
  refine transport W p q h (fun t _ => rel t) dy dz dv hs ?_
  have k : related Q (velocity (scaled W.n W.c) (W.G p)) B (Z s) := by
    rw [a.rows]
    exact induced C D.ho a.law reg (inside s hs) hg rg
  have l : velocity (scaled W.n W.c) (W.C p) (Q (Z s)) = fderiv ℝ Q (Z s) (A (Z s)) := by
    rw [a.rows]
    exact push C D.ho a.law reg (inside s hs) hj.1 hj.2 rj
  have b := natural k (h s hs) (q s hs)
    ((ClockDecode.smooth _ _).differentiable one_ne_zero _) db
    ((ClockDecode.smooth _ _).differentiable one_ne_zero _) (dy s hs)
  rw [terminal W _ _ _ (rel s),Function.comp_apply,l,ClockLie.tangent,term,pulse,map_add,← b]
  rfl

end Gravity.ClockLie

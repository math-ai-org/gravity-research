module
public import Gravity.ClockEncodedPulse

/-! Recover a physical symplectic product without assuming that the
transported symbol factors through the decoder off the pure chart.
Use the calibrated linear observable with the same tangent instead. -/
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

def dual (C : Chart V τ n) (u : V) : V →L[ℝ] ℝ :=
  ((n:ℝ)*2) • (Complex.imCLM.comp (((innerSL ℂ (C.T u)).restrictScalars ℝ).comp C.T))

theorem dualEval (hn : 0 < n) (u v : V) : dual C u v = C.form u v := by
  have e := C.pairing u (C.T v)
  rw [C.retract,omega] at e
  change ((n:ℝ)*2)*⟪C.T u,C.T v⟫.im = _
  rw [mul_assoc,e,mul_inv_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]

theorem dualValue {x : V} (mem : x ∈ R) (reg : ContDiff ℝ ∞ C.Ψ)
    (inside : ‖encode C x‖ < 1) (L : V →L[ℝ] ℝ) (v : V) :
    d (D.test L) (embed C D.o x) (fderiv ℝ (embed C D.o) x v) = L v := by
  have k := ((regular (D.test L)).differentiable (by norm_num) (embed C D.o x)).hasFDerivAt.comp x
    ((smoothAt C D.o reg inside).differentiableAt (by norm_num)).hasFDerivAt
  have l := L.hasFDerivAt.congr_of_eventuallyEq (symbolOn C (D.out _ _ mem))
  exact DFunLike.congr_fun (k.unique l) v

theorem physicalPair {x : V} (mem : x ∈ R) (reg : ContDiff ℝ ∞ C.Ψ)
    (inside : ‖encode C x‖ < 1) (a : Aligned D W x)
    (p q : P) (s t : ℝ) (u v : V)
    (du : velocity (scaled W.n W.c) (W.F s p) (point (ClockPackets.centerPoint W.o)) =
      fderiv ℝ (embed C D.o) x u)
    (dv : velocity (scaled W.n W.c) (W.F t q) (point (ClockPackets.centerPoint W.o)) =
      fderiv ℝ (embed C D.o) x v) :
    form (symplectic σ) (mode W p s) (mode W q t) = Complex.I / 2 * (C.form u v : ℂ) := by
  have hn : 0 < n := a.rows ▸ W.positive
  let L := dual C u
  let z := embed C D.o x
  have h : point (ClockPackets.centerPoint W.o) = z := a.start
  have eq : velocity (scaled W.n W.c) (D.test L) z = fderiv ℝ (embed C D.o) x u := by
    rw [a.rows]
    exact push C D.ho a.law reg inside L.differentiableAt
      (fun w => by rw [L.fderiv]; exact (dualEval hn u w).symm) (D.out L x mem)
  have r : Relations (scaled W.n W.c) z := relations a.law W.n _
  have e (f : Test (Fin D.m)) :
      tensor (scaled W.n W.c) z (d f z) = velocity (scaled W.n W.c) f z :=
    PiLp.ext fun i => (velo f z i).symm
  have law := skew r (d (W.F t q) z) (d (D.test L) z)
  rw [h] at du dv
  rw [e,e,dv,eq,dualValue D mem reg inside,show L = dual C u from rfl,dualEval hn] at law
  have b := ClockDecode.bracket W p q s t
  rw [h,du] at b
  rw [dApply] at law
  have real := realDerivative _ (pulledReal W t q) z (fderiv ℝ (embed C D.o) x u)
  rw [← real,law,Complex.ofReal_neg] at b
  apply mul_left_cancel₀ (show (2:ℂ)*Complex.I ≠ 0 by simp)
  rw [b]
  field_simp
  ring_nf
  simp

end Gravity.ClockLie

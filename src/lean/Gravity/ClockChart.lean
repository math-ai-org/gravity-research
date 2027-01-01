module
public import Gravity.ClockFlux

/-! Express the second- and first-derivative lapse coefficients in a
moving orthonormal frame. At the base point the frame is normal. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

structure Chart where
  patch : Set Patch
  op : IsOpen patch
  origin : Patch
  inside : origin ∈ patch
  mom : Patch → X
  grad : Patch → I → ℝ
  frame : I → I → Patch → ℝ
  density : Patch → ℝ
  gamma : I → I → I → Patch → ℝ
  normal : ∀ i j, frame i j origin = if i = j then 1 else 0
  parallel : ∀ i j, HasFDerivAt (frame i j) (0 : Patch →L[ℝ] ℝ) origin
  volume : density origin = 1
  constant : HasFDerivAt density (0 : Patch →L[ℝ] ℝ) origin
  flat : ∀ i j k, gamma i j k origin = 0
  diff : DifferentiableAt ℝ mom origin

namespace Chart
variable (q : Chart)
def center := q.mom q.origin
def jet (j : I) := fderiv ℝ q.mom q.origin (dir j)
def slope := q.grad q.origin

def flux (f : X → ℝ) (b e : ℝ) (i j : I) (y : Patch) :=
  q.density y * ∑ k, ∑ l, q.frame i k y * q.frame j l y * R f b e k l (q.mom y)

def drift (f : X → ℝ) (b c e : ℝ) (i : I) (y : Patch) :=
  (∑ j, ∑ k, q.gamma i j k y * q.flux f b e j k y) +
    q.density y * ∑ k, q.frame i k y *
      (e*(trK f (q.mom y)*q.grad y k - 2*∑ l, K f k l (q.mom y)*q.grad y l) +
       2*c*V f (q.mom y)*q.grad y k)

theorem fluxDeriv {f : X → ℝ} (b e : ℝ) (reg : ContDiffAt ℝ 3 f q.center) (i j : I) :
    partialD j (q.flux f b e i j) q.origin =
      fderiv ℝ (R f b e i j) q.center (q.jet j) := by
  let g := fun k l (y : Patch) => q.frame i k y * q.frame j l y * R f b e k l (q.mom y)
  let d (k l : I) := (q.frame i k q.origin * q.frame j l q.origin) •
    ((fderiv ℝ (R f b e k l) q.center).comp (fderiv ℝ q.mom q.origin))
  have dd (k l : I) : HasFDerivAt (g k l) (d k l) q.origin := by
    have h := ((regularR reg b e k l).differentiableAt (by norm_num)).hasFDerivAt
    have t := ((q.parallel i k).fun_mul (q.parallel j l)).fun_mul
      (h.comp q.origin q.diff.hasFDerivAt)
    simpa [g, d, center, Function.comp_def] using! t
  have h := q.constant.fun_mul (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => dd k l)
  unfold partialD flux
  rw [h.fderiv]
  simp [d, q.normal, q.volume, jet, mul_ite, ite_smul]

theorem normalDivergence {f : X → ℝ} (b c e : ℝ) (reg : ContDiffAt ℝ 3 f q.center) (i : I) :
    divergence (q.flux f b e) (q.drift f b c e) q.origin i =
    response f b c e q.center q.jet q.slope i := by
  simp only [divergence, q.fluxDeriv b e reg, response, drift, q.normal, q.volume,
    q.flat, zero_mul, Finset.sum_const_zero, one_mul, ite_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, zero_add, center, slope]
  ring

def closed (f : X → ℝ) (b c e : ℝ) :=
  ∀ N M, test q.patch N → test q.patch M →
    bracket (q.flux f b e) (q.drift f b c e) N M = 0

theorem vanishing {f : X → ℝ} {b c e : ℝ} (reg : ContDiffAt ℝ 3 f q.center)
    (a : ∀ i j, ContDiff ℝ 1 (q.flux f b e i j))
    (d : ∀ i, Continuous (q.drift f b c e i)) (weak : q.closed f b c e) (i : I) :
    response f b c e q.center q.jet q.slope i = 0 := by
  rw [← q.normalDivergence b c e reg]
  exact divergence_zero a d q.op weak q.inside i

end Chart
end Gravity.ClockKinetic

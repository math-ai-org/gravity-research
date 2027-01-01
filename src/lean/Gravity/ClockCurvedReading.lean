module
public import Gravity.ClockCurvedFunctional

/-! Evaluate the Euler density on the lapse jet. This gives a local
expression for a functional derivative on arbitrary curved backgrounds. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Jet
open MeasureTheory Filter Topology Set
open scoped ContDiff
variable (b c e : ℝ) (k : Matrix3) (v : ℝ)

def onJet (u : I → ℝ) (s : Second) (Z t : ℝ) (n : I → ℝ) (H : Matrix3) :=
  t * Z + dPotential b c e unitMetric ((0,u),s)
    (0,firstJet k v (-n),secondJet k v H)

namespace Background
variable {p : Background} (a : Fiber p)

def rest := eulerDensity b c e k v a 1 0

theorem atOrigin {N : Patch → ℝ} (n : smooth N) :
    eulerDensity b c e k v a N 0 =
    onJet b c e k v (p.w 0).1.2 (p.w 0).2 (rest b c e k v a)
      (N 0) (partialGrad N 0) (partialHess N 0) := by
  have d := adjointRate (p.regularL b c e k v) (p.regularQ b e k v) N n 0
    (p.flatQ b e k v)
  rw [p.differentialAt,p.one,one_mul,p.unit] at d
  have w : p.w 0 = ((0,(p.w 0).1.2),(p.w 0).2) := by rw [← p.normal]
  conv_lhs => unfold eulerDensity
  rw [onJet,rest,eulerDensity,Pi.one_apply,one_mul,← w]
  unfold partialGrad partialHess
  rw [sub_eq_iff_eq_add.mp d]
  simp only [Pi.neg_def]
  ring

/-- A single continuous density gives the variation for every compact
test perturbation and the pointwise response used in the bracket. -/
theorem reading {N : Patch → ℝ} (n : smooth N) (nc : HasCompactSupport N) :
    (∀ η, smooth η → HasCompactSupport η →
      HasDerivAt (smeared b c e k v a N η)
        (∫ x, eulerDensity b c e k v a N x * η x) 0) ∧
    eulerDensity b c e k v a N 0 =
      onJet b c e k v (p.w 0).1.2 (p.w 0).2 (rest b c e k v a)
        (N 0) (partialGrad N 0) (partialHess N 0) :=
  ⟨fun _ d h => variation b c e k v a n nc d h,atOrigin b c e k v a n⟩

end Background

end Gravity.ClockKinetic.Jet

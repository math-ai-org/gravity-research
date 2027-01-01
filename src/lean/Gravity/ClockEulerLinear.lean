module
public import Gravity.ClockEulerSupport

/-! Linearity in the test direction and the exact formula for
the derivative under a compact configuration probe. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)
variable {f d : Patch → Site} {x : Patch} {p : Site}
variable (a : Honest f) (b : Honest d) (h : (metric (f x).1).PosDef)
variable {N : Patch → ℝ} (n : smooth N)
variable {η : Patch → ℝ} {O : Set Patch} (k : test O η) (w : X)

variable (B U : ℝ) (P : X)

theorem shapeScale (u w : X) (t : ℝ) :
    shape u (t • w) = t • shape u w := by
  change (metric u)⁻¹ * (t • curvature w) = _
  rw [Matrix.mul_smul]
  rfl

theorem raisedScale (u w : X) (t : ℝ) (Q : Matrix3) :
    tr (raised (upper u) (tensor (t • w))) Q = t * tr (raised (upper u) (tensor w)) Q := by
  have e (i j : I) :
      raised (upper u) (tensor (t • w)) i j = t * raised (upper u) (tensor w) i j := by
    simp only [raised,tensor,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [tr,e,mul_assoc,Finset.mul_sum]

theorem reactionScale (t : ℝ) :
    reaction B U p P N x (t • w) = t * reaction B U p P N x w := by
  simp only [reaction,stress,geoRate,sourceRate,force,shear,response,shapeScale,
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,raisedScale,Pi.smul_apply]
  ring

def variation (B U : ℝ) (f d : Patch → Site) (P : Patch → X) (N : Patch → ℝ) (x : Patch) :=
  deriv (fun t : ℝ => N x * canonical B U (f x + t • d x) (P x)) 0

include a k n
theorem variationValue (pos : ∀ y ∈ O, (metric (f y).1).PosDef) (R : Patch → X) (x : Patch) :
    variation B U f (probe η w) R N x =
      η x * reaction B U (f x) (R x) N x w -
        B * div (surface f (probe η w) N) x + div (flow f (probe η w) N) x := by
  by_cases hx : x ∈ tsupport η
  · rw [variation,(configurationLine a (probeGenuine k w) (pos x (supported k hx)) n B U (R x)).deriv]
    exact congrArg (fun s => s - B * div (surface f (probe η w) N) x +
      div (flow f (probe η w) N) x) (reactionScale w B U (R x) (η x))
  have z (j : I) :
      (surface f (probe η w) N j =ᶠ[𝓝 x] (fun _ => 0)) ∧
      (flow f (probe η w) N j =ᶠ[𝓝 x] (fun _ => 0)) := by
    apply Filter.eventually_and.mp
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx] with y hy
    exact zeroBoundary (probeZero k w hy) j
  have r (j) : partialD j (surface f (probe η w) N j) x = 0 := by
    rw [partialD,(z j).1.fderiv_eq]
    simp
  have u (j) : partialD j (flow f (probe η w) N j) x = 0 := by
    rw [partialD,(z j).2.fderiv_eq]
    simp
  simp [variation,probeZero k w hx,image_eq_zero_of_notMem_tsupport hx,div,r,u]

end Gravity.ClockRecursion.Space

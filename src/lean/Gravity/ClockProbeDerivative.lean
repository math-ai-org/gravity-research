module
public import Gravity.ClockLocalProbe

/-! Differentiation of smeared observables. The derivative is taken
in the continuous field norm, so both evaluation at a point and the
spatial integral can be applied to that same derivative. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockLocal
open TorusModes TorusContinuous TorusGradient
open TorusParseval (Torus volume48)
open TorusLocal (Point sample extract)
open TorusFrame (Components)
open TorusCoefficients (order)
open TorusJetDensity (base unpack)
open TorusCauchy (dx)
open TorusGraph (Slot)
open TorusADM (Spatial Split Shift space)
open TorusCoordinates (Mat)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix ContDiff
variable {s : ℕ} (h : 6 ≤ s)
open HarmonicJets (Index Vec)
open TorusParseval (K)
open TorusCoefficients (average)
open TorusCauchyLimit (coupling)
open TorusDynamical (lift)
open TorusSpacetime (Field)
open ClockProbe (Variation test)
open ClockSlice (valid)
open MeasureTheory
variable {X : Field} {g t B : ℝ} {T : Slab}

def C (B : ℝ) (j : K × Index) := average ∘ constraintMap h B j
def G (B : ℝ) (j : K × Index) := average ∘ clockMap h B j

theorem integral {x : ℝ → Phase} {v : Phase} {F : Phase → C(Torus,ℝ)}
    {m : ℝ → Torus → ℝ} (d : HasDerivAt x v 0)
    (c : ContDiffAt ℝ ∞ F (x 0)) (e : ∀ᶠ r in 𝓝 (0:ℝ), ∀ z, m r z = F (x r) z) :
    fderiv ℝ (average ∘ F) (x 0) v = ∫ z, deriv (fun r => m r z) 0 ∂volume48 := by
  have b := (c.differentiableAt (by simp)).hasFDerivAt
  rw [(average.hasFDerivAt.comp _ b).fderiv]
  apply integral_congr_ae
  filter_upwards with z
  have u := (ContinuousMap.evalCLM ℝ z : C(Torus,ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
    (b.comp_hasDerivAt 0 d)
  exact ((u.congr_of_eventuallyEq (f₁ := fun r => m r z) (e.mono fun _ l => l z)).deriv).symm

theorem smoothBaseC {x : Phase} (nz : B ≠ 0) (r : valid (order h) x) (j : K × Index) :
    ContDiffAt ℝ ∞ (C h B j) x :=
  average.contDiff.contDiffAt.comp x (smoothC h nz r j)

theorem smoothBaseG {x : Phase} (r : valid (order h) x) (j : K × Index) :
    ContDiffAt ℝ ∞ (G h B j) x :=
  average.contDiff.contDiffAt.comp x (smoothG h r B j)

variable {h} (v : Variation h g T X) (ht : t ∈ T.closed)
include ht

theorem nearLift (B : ℝ) :
    ∀ᶠ r in 𝓝 (0:ℝ), valid (order h) (lift B h (v.family r) t) :=
  (v.tangent.charts _ ht).mono fun _ l => ClockSlice.regularLift h B l

theorem linearC (hg : g ≠ 0) (j : K × Index) :
    fderiv ℝ (C h (coupling g) j) (lift (coupling g) h X t) (v.phase t) = v.dC t j := by
  have nz := TorusCauchyLimit.nonzero hg
  have r := nearLift v ht (coupling g)
  rw [← congrArg (fun R => lift (coupling g) h R t) v.tangent.origin]
  exact integral (v.differential _ ht) (smoothC h nz r.self_of_nhds j)
    (r.mono fun _ a => valueC h nz a j)

theorem linearG (j : K × Index) :
    fderiv ℝ (G h (coupling g) j) (lift (coupling g) h X t) (v.phase t) = v.dG t j := by
  have r := nearLift v ht (coupling g)
  rw [← congrArg (fun R => lift (coupling g) h R t) v.tangent.origin]
  exact integral (v.differential _ ht) (smoothG h r.self_of_nhds _ j)
    (r.mono fun _ a => valueG h a _ j)

end Gravity.ClockLocal

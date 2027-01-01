module
public import Gravity.ClockStaticLimit
public import Gravity.ClockLocalTests
public import Gravity.ClockBallDevice

/-! Smooth extension of a local jet density near the target datum.
The cutoff is chosen independently of the lapse and shift tests. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockStatic
open Filter Set Topology MeasureTheory
open TorusModes TorusParseval TorusFrame TorusContinuous
open ClockLocal (Jet jet)
open TorusCoefficients (average)
open TorusTail (smoother)
open TorusGraph (Slot)
open TorusRegularPath (Smooth)
open ClockSource
open scoped RealInnerProductSpace ContDiff
variable {s : ℕ} (h : 6 ≤ s) {F : Jet → ℝ} {x : Phase}
open TorusEmbedding (embed project)
open TorusScheme (filtered)
open ClockApprox (Fast fieldOf response pull ScalarField)
open TorusConsistency (cost)
open Metric

theorem patch (r : Regular h x F) :
    ∃ f : Phase → ScalarField, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 x] fieldOf h F := by
  obtain ⟨a,ha,k⟩ := nhds_basis_closedBall.mem_iff.mp r
  let b : ContDiffBump x := ⟨a/2,a,half_pos ha,half_lt_self ha⟩
  refine ⟨fun y => b y • fieldOf h F y,contDiff_iff_contDiffAt.mpr (fun y => ?_),?_⟩
  · by_cases e : y ∈ closedBall x a
    · exact b.contDiff.contDiffAt.smul (ClockApprox.regular h (k e)).1
    have nb : y ∉ tsupport b := by rw [b.tsupport_eq];exact e
    refine (contDiffAt_const (c := (0:ScalarField))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp nb] with z hz
    simp [show b z = 0 from hz]
  filter_upwards [b.eventuallyEq_one] with y hy
  simp [show b y = 1 from hy]

variable {m : ℕ}

def read (r : Regular h x F) (m : ℕ) : H →ₗ[ℝ] (Modes m → ℝ) where
  toFun v z := smear v ((patch h r).choose (filtered s m z))
  map_add' v w := by ext z; simp
  map_smul' a v := by ext z; simp

theorem regularRead (r : Regular h x F) (m : ℕ) :
    ContDiff ℝ ∞ (fun y : H × Modes m => read h r m y.1 y.2) :=
  (smear.contDiff.comp contDiff_fst).clm_apply
    ((patch h r).choose_spec.1.comp ((filtered s m).contDiff.comp contDiff_snd))

def seed (s m : ℕ) (x : Phase) := TorusEmbedding.project s m x

theorem filteredAt (s m : ℕ) (x : Phase) :
    filtered s m (seed s m x) = TorusModes.filter m x := by
  rw [filtered,seed,ContinuousLinearMap.comp_apply,TorusEmbedding.partialSum,TorusEmbedding.absorption]

theorem agreements (r : Regular h x F) :
    ∀ᶠ m in atTop, ∀ v : H,
      read h r m v =ᶠ[𝓝 (seed s m x)] fun z => energy h F v (filtered s m z) := by
  have t : Tendsto (fun m => filtered s m (seed s m x)) atTop (𝓝 x) := by
    simp only [filteredAt]
    exact filterApprox _
  filter_upwards [t.eventually (eventually_eventually_nhds.2 (patch h r).choose_spec.2)] with m hm v
  filter_upwards [(filtered s m).continuous.continuousAt.eventually hm] with z hz
  exact congrArg (smear v) hz

theorem valueLimit (r : Regular h x F) (v : H) :
    Tendsto (fun m => read h r m v (seed s m x)) atTop (𝓝 (energy h F v x)) := by
  have c : ContinuousAt (energy h F v) x :=
    (smear v).continuous.continuousAt.comp (ClockApprox.regular h r.self_of_nhds).1.continuousAt
  apply (c.tendsto.comp (filterApprox x)).congr'
  filter_upwards [agreements h r] with m hm
  simpa only [Function.comp_apply,filteredAt] using (hm v).self_of_nhds.symm

theorem vectorLimit (r : Regular h x F) :
    ∀ᶠ m in atTop, ∀ v : H,
      ClockHamilton.vector (read h r m v) (seed s m x) = kick h F x m v := by
  filter_upwards [agreements h r,(filterApprox x).eventually r] with m hm fm v
  have a := (smear v).hasFDerivAt.comp (TorusModes.filter m x)
    ((ClockApprox.regular h fm).1.differentiableAt (by simp)).hasFDerivAt
  rw [← filteredAt s m x] at a
  rw [ClockHamilton.vector,(hm v).fderiv_eq]
  have b := (a.comp _ (filtered s m).hasFDerivAt).fderiv
  change fderiv ℝ (fun z => energy h F v (filtered s m z)) (seed s m x) = _ at b
  rw [b,filteredAt]
  rfl

end Gravity.ClockStatic

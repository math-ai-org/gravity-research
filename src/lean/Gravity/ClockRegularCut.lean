module
public import Gravity.ClockProbeDerivative
public import Gravity.ClockSpectrum

/-! Both observables use one cutoff in the regular ADM chart. Its
plateau exhausts every compact subset on which the metric splits.
The spin band's own regularity condition need not imply this split. -/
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
open TorusScheme (filtered bound)
open ClockExperiment (Sources)
open Metric
attribute [local instance] InnerProductSpace.rclikeToReal
variable {m : ℕ}

def safe (m : ℕ) :=
  ⋂ y ∈ {x | valid (order h) x}ᶜ, {x : Phase | TorusScheme.radius m ≤ dist x y}

theorem closed (m : ℕ) : IsClosed (safe h m) :=
  isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_id.dist continuous_const)

theorem inside {x : Phase} (a : x ∈ safe h m) : valid (order h) x := by
  by_contra l
  have e : TorusScheme.radius m ≤ dist x x := mem_iInter₂.mp a x l
  exact (TorusScheme.radiusPos m).not_ge (by simpa using e)

def plateau (m : ℕ) :=
  closedBall (0 : Modes m) (bound m) ∩ filtered s m ⁻¹' safe h m

theorem guard (m : ℕ) :
    ∃ b : Modes m → ℝ, ContDiff ℝ ∞ b ∧
      (∀ x ∈ plateau h m, ∀ᶠ y in 𝓝 x, b y = 1) ∧
      ∀ x, ¬valid (order h) (filtered s m x) → ∀ᶠ y in 𝓝 x, b y = 0 := by
  let L := (stdOrthonormalBasis ℝ (Modes m)).repr
  let U := filtered s m ⁻¹' {x | valid (order h) x}
  have u : IsOpen U := (regular h).preimage (filtered s m).continuous
  have k : IsCompact (plateau h m) := (isCompact_closedBall _ _).inter_right
    ((closed h m).preimage (filtered s m).continuous)
  have l : plateau h m ⊆ U := fun _ hx => inside h hx.2
  have o : IsOpen (L '' U) := L.toHomeomorph.isOpenMap _ u
  obtain ⟨f,d,_,onK,offU⟩ := SpinSymbol.cutoff (k.image L.continuous) o (image_mono l)
  refine ⟨f ∘ L,d.comp L.contDiff,fun x hx => ?_,fun x hx => ?_⟩
  · exact L.continuous.continuousAt.eventually (onK _ (mem_image_of_mem _ hx))
  have e : L x ∉ L '' U := fun w => hx ((L.injective.mem_set_image).mp w)
  exact L.continuous.continuousAt.eventually (offU _ e)

def cutoff (m : ℕ) (F : Phase → ℝ) (x : Modes m) :=
  (guard h m).choose x * F (filtered s m x)

theorem smooth {F : Phase → ℝ}
    (d : ∀ x, valid (order h) x → ContDiffAt ℝ ∞ F x) :
    ContDiff ℝ ∞ (cutoff h m F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases e : valid (order h) (filtered s m x)
  · exact (guard h m).choose_spec.1.contDiffAt.mul
      ((d _ e).comp x (filtered s m).contDiff.contDiffAt)
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(guard h m).choose_spec.2.2 x e] with y hy
  simp [cutoff,hy]

theorem agrees {x : Modes m} (a : x ∈ plateau h m) (F : Phase → ℝ) :
    cutoff h m F =ᶠ[𝓝 x] F ∘ filtered s m := by
  filter_upwards [(guard h m).choose_spec.2.1 x a] with y hy
  simp [cutoff,hy]

end Gravity.ClockLocal

module
public import Gravity.ClockEvent

/-! The path varies the fields freely. Only the first derivatives of
the reduced metric equation and the matter equation have to vanish. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockWave
open HarmonicJets (Index Vec Two)
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusPartial TorusRicci TorusCarrier TorusEinstein TorusRecovery
open TorusBianchi TorusCoordinateField TorusUniform Set Filter Topology
variable {X : Field} {I : Set ℝ} {T : Slab} {N : ℝ → Torus → ℝ}
  {β : ℝ → Torus → TorusADM.Shift} {u : Index → Event → ℝ}
open TorusBalance TorusStressBalance TorusConstraintWave TorusRules TorusCurvature
variable {p : Event} {κ : ℝ}
open TorusRegularPath (SpaceTime)
open scoped ContDiff
variable {A : ℝ → Field}

def defect (κ : ℝ) (X : Field) (i j : Index) (p : Event) :=
  tensor κ X i j p - strain (TorusRicci.clock X) i j p + square (TorusRicci.clock X) i j p

theorem reducedDefect {B : ℝ} (cal : 2*B*κ = 1) (i j : Index) :
    B * defect κ X i j p = 2 * (B * (ricci X p i j + TorusReduced.correction X p i j) -
      w X p i * w X p j / 2) := by
  unfold defect tensor combine ricComponent TorusReduced.correction gradient square strain
  linear_combination -w X p i * w X p j * cal

structure Linearized (T : Slab) (κ : ℝ) (X : Field) (A : ℝ → Field)
    (u : Index → Event → ℝ) : Prop where
  origin : A 0 = X
  domain : ∀ p : Event, p.1 ∈ T.core → ∀ᶠ r in 𝓝 (0 : ℝ), ∃ V, Region V (A r) ∧ p.1 ∈ V
  metric : ∀ p : Event, p.1 ∈ T.core → ∀ i j, DifferentiableAt ℝ (fun r => M (A r) p i j) 0
  scalar : ∀ p : Event, p.1 ∈ T.core → ∀ k, DifferentiableAt ℝ (fun r => gradient (A r) k p) 0
  reg : ∀ p : Event, p.1 ∈ T.core → ∀ i j, regular (fun r => tensor κ (A r) i j) p
  gauge : ∀ p : Event, p.1 ∈ T.closed → ∀ i, regular (fun r => TorusRicci.clock (A r) i) p
  variation : ∀ p : Event, p.1 ∈ T.closed → ∀ᶠ q in 𝓝 p, ∀ i,
    HasDerivAt (fun r => TorusRicci.clock (A r) i q) (u i q) 0
  field : ∀ p : Event, p.1 ∈ T.closed → ∀ i j, HasDerivAt (fun r => defect κ (A r) i j p) 0 0
  matter : ∀ p : Event, p.1 ∈ T.core →
    HasDerivAt (fun r => divergence (A r) (gradient (A r)) p) 0 0

def Harmonic (T : Slab) (X : Field) :=
  ∀ p : Event, p.1 ∈ T.closed → ∀ i, TorusRicci.clock X i p = 0

theorem nearCore (h : p.1 ∈ T.core) : ∀ᶠ q in 𝓝 p, q.1 ∈ T.core :=
  continuousAt_fst (isOpen_Ioo.mem_nhds h)

variable (l : Linearized T κ X A u) include l

theorem derivative (g : Harmonic T X) (t : p.1 ∈ T.closed) (i j : Index) :
    HasDerivAt (fun r => tensor κ (A r) i j p) (strain u i j p) 0 := by
  have d (a b : Index) := exchange (l.gauge p t b)
    ((l.variation p t).mono fun _ hq => hq b) a
  have z := ((l.variation p t).self_of_nhds i).fun_mul ((l.variation p t).self_of_nhds j)
  simp only [l.origin,g p t,mul_zero,zero_mul,add_zero] at z
  have w := ((l.field p t i j).sub z).add ((d i j).add (d j i))
  rw [sub_zero,zero_add] at w
  apply w.congr_of_eventuallyEq
  filter_upwards with r
  simp [defect,strain,square]

theorem derivativeDM (t : p.1 ∈ T.core) (j : Index) : DifferentiableAt ℝ (fun r => TorusBalance.dm (A r) j p) 0 := by
  have d : DifferentiableAt ℝ (fun r => -∑ i, M (A r) p j i * TorusRicci.clock (A r) i p) 0 :=
    (DifferentiableAt.fun_sum fun i _ =>
      (l.metric p t j i).mul ((l.variation p (Ioo_subset_Icc_self t)).self_of_nhds i).differentiableAt).neg
  apply d.congr_of_eventuallyEq
  filter_upwards [l.domain p t] with r hr
  obtain ⟨V,h,m⟩ := hr
  exact TorusBalance.gauge h m j

end Gravity.ClockWave

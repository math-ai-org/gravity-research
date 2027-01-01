module
public import Gravity.ClockNormalProjection

/-! Propagate variations of the measured momentum and the normal
projections, with the pulse inserted on any slice of the slab. -/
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
open TorusCauchyLimit (coupling calibration)
open TorusFromData (Evolution)
open TorusADMOpen (time drift)
variable {g : ℝ} {d : TorusCauchy.Data} {s t : ℝ}
open scoped Matrix.Norms.Operator Matrix
open TorusCoordinates (Mat)
open TorusDensitized (entry)
open TorusRecovery (spacetime)
open TorusEinstein (residual trace)
open ClockADM (variationZero chartAt)

structure Tangent (T : Slab) (κ : ℝ) (X : Field) (A : ℝ → Field) (u : Index → Event → ℝ)
    : Prop extends Linearized T κ X A u where
  charts : ∀ t ∈ T.closed, ∀ᶠ r in 𝓝 (0:ℝ), chartAt (A r) t
  continuous : ∀ t ∈ T.closed, ∀ z, ContinuousAt (fun r => G (A r) (t,z)) 0
  smooth : ∃ V : Set ℝ, IsOpen V ∧ T.closed ⊆ V ∧ ∀ t ∈ V, ∀ i, At (u i) t

def silent {n : ℕ} (h : 6 ≤ n) (g : ℝ) (A : ℝ → Field) (t : ℝ) :=
  (∀ z f, HasDerivAt (fun r => ClockADM.sampled h (coupling g) (A r) t z f) 0 0) ∧
    ∀ z i, HasDerivAt (fun r => projected (g^2) (A r) (t,z) i) 0 0

variable {n : ℕ} (h : 6 ≤ n) (hg : g ≠ 0) (adm : TorusCanonical.constraints (coupling g) d)
    (sol : Evolution (coupling g) d T X) (v : Tangent T (g^2) X A u)
include hg adm sol v

theorem identify (ht : t ∈ T.closed) : silent h g A t ↔ kernel X u t := by
  obtain ⟨J,o,m,w,b,_,harmonic,eq⟩ := background hg adm sol
  have m₀ : chartAt X t := ⟨J,o,m ht,w,b⟩
  have dc (z : Torus) : HasDerivAt (fun r => C (A r) (t,z))
      (fun i => u i (t,z)) 0 := hasDerivAt_pi.mpr (v.variation (t,z) ht).self_of_nhds
  have z₀ (z : Torus) : C (A 0) (t,z) = 0 := by
    rw [v.origin]
    exact funext (harmonic (t,z) ht)
  unfold silent kernel
  apply and_congr
  · apply forall_congr'
    intro z
    rw [ClockADM.variationIff h (TorusCauchyLimit.nonzero hg) (v.charts t ht) z
      (v.continuous t ht z) (dc z) (z₀ z)]
    exact funext_iff
  apply forall_congr'
  intro z
  apply forall_congr'
  intro i
  have e := projectedDerivative v.toLinearized harmonic ht z m₀ (v.continuous t ht z)
    (eq (t,z) ht) i
  exact ⟨fun w => e.unique w,fun he => by simpa only [he] using e⟩

theorem propagation (hs : s ∈ T.closed) (ht : t ∈ T.closed)
    (start : silent h g A s) : silent h g A t :=
  (identify h hg adm sol v ht).mpr (preserve hg adm sol
    ⟨⟨A,v.toLinearized⟩,v.smooth⟩ hs ht ((identify h hg adm sol v hs).mp start))

end Gravity.ClockWave

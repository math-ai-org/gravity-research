module
public import Gravity.ClockCanonicalInsertion

/-! The clock can be inserted by exact retiming or directly by
its Hamiltonian vector field. The latter only fixes a first jet. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockProbe
open TorusParseval (K)
open TorusModes
open HarmonicJets (Index)
open TorusCauchyLimit (coupling)
open TorusSpacetime (Field)
variable {g : ℝ} {T : Slab} {X : Field} {n : ℕ} {h : 6 ≤ n}

def generated (v : ClockProbe.Variation h g T X) (s : ℝ) (j : K × Index) :=
  (∃ a : ClockADM.chartAt X s, ClockSlice.Vertical v.family s (ClockSlice.data a) (test j)) ∨
  ClockTranslation.Generates h (coupling g) (TorusDynamical.lift (coupling g) h X s)
    (v.phase s) j

structure Pullback (h : 6 ≤ n) (g : ℝ) (T : Slab) (X : Field)
    (good : Variation h g T X → Prop) (y : Channel → Path T) (w : K × Index → Path T) : Prop where
  evolve : ∀ i t, t ∈ T.closed → ∃ v : Variation h g T X, good v ∧ v.base = (y i).val t
  insert : ∀ j s, s ∈ T.closed → ∃ v : Variation h g T X, good v ∧ v.base = (w j).val s ∧ generated v s j
  constraint : ∀ (v : Variation h g T X), good v → ∀ t, t ∈ T.closed → ∀ k i,
    symplectic 0 ((y (k,false,i)).val t) v.base = v.dC t (k,i)
  clock : ∀ (v : Variation h g T X), good v → ∀ s, s ∈ T.closed → ∀ j,
    symplectic 0 ((w j).val s) v.base = v.dG s j
  rate : ∀ t ∈ T.closed, ∀ k i, (y (k,true,i)).val t = -(w (k,i)).slope t

end Gravity.ClockProbe

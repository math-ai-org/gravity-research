module
public import Gravity.ClockProbeFlow

/-! Unequal-time brackets. First propagate a vertical pulse from its
insertion slice. Antisymmetry gives all four clock readings on each
transported pulse. Reconstructing the gauge variation then kills the
constraint readings. No constraint bracket is used as a premise. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockProbe
open TorusParseval (K Torus volume48)
open TorusModes
open HarmonicJets (Vec Index)
open MeasureTheory Filter Set Topology
open scoped Matrix.Norms.Operator Matrix
open TorusPartial TorusCoordinateField
open TorusCauchyLimit (coupling)
open TorusSpacetime (Field)
open TorusFromData (Evolution)
open TorusCauchy (Data)
open TorusRecovery (spacetime)
open ClockADM (row along multiplier)
variable {g B s t : ℝ} {D : Data} {T : Slab} {X : Field}
  {Y : ℝ → Field} {u : Index → Event → ℝ}
open ClockQuadratureTime (Curve)
open TorusDynamical (lift)
open TorusCoefficients (order)
variable {n : ℕ} {h : 6 ≤ n}

variable {good : Variation h g T X → Prop} {y : Channel → Path T} {w : K × Index → Path T}

theorem skew (a b : Phase) (z : symplectic 0 a b = 0) : symplectic 0 b a = 0 := by
  change pair 0 b.snd (lower 1 a.fst) - pair 0 a.snd (lower 1 b.fst) = 0 at z
  change pair 0 a.snd (lower 1 b.fst) - pair 0 b.snd (lower 1 a.fst) = 0
  exact sub_eq_zero.mpr (sub_eq_zero.mp z).symm

theorem pairZero (p : Pullback h g T X good y w) (wide : T.lo < T.hi)
    (v : Variation h g T X) (hv : good v) (zero : ∀ t ∈ T.closed,
      ClockSlice.silent h (coupling g) v.family t) (ht : t ∈ T.closed) (i : Channel) :
    symplectic 0 ((y i).val t) v.base = 0 := by
  obtain ⟨k,b,i⟩ := i
  cases b with
  | false => exact (p.constraint v hv t ht k i).trans (v.zero (zero t ht) _).1
  | true =>
    rw [p.rate t ht k i,map_neg]
    change -symplectic 0 ((w (k,i)).slope t) v.base = 0
    rw [neg_eq_zero]
    apply stationary (f := fun s => symplectic 0 ((w (k,i)).val s) v.base) wide ht
    · exact ((symplectic 0).flip v.base).hasFDerivAt.comp_hasDerivAt _ ((w (k,i)).deriv _ ht)
    intro s hs
    exact (p.clock v hv s hs _).trans (v.zero (zero s hs) _).2

variable (hg : g ≠ 0) (adm : TorusCanonical.constraints (coupling g) D)
    (sol : Evolution (coupling g) D T X) (wide : T.lo < T.hi) (p : Pullback h g T X good y w)
include hg adm sol wide p

theorem cross (ht : t ∈ T.closed) (i : Channel) (hs : s ∈ T.closed) (j : K × Index) :
    symplectic 0 ((w j).val s) ((y i).val t) = 0 := by
  obtain ⟨v,hv,e,r⟩ := p.insert j s hs
  rw [← e]
  apply skew
  refine pairZero p wide v hv ?_ ht i
  intro a ha
  rcases r with ⟨_,r⟩ | r
  · exact ClockSlice.vertical h hg adm sol v.tangent v.jet hs r ha
  exact ClockSlice.invariant h hg adm sol v.tangent v.jet hs ha
    (ClockTranslation.insertion hg v hs r)

theorem isotropic (i j : Channel) (s t : ℝ) (hs : s ∈ T.closed) (ht : t ∈ T.closed) :
    symplectic 0 ((y i).val s) ((y j).val t) = 0 := by
  obtain ⟨v,hv,e⟩ := p.evolve j t ht
  rw [← e]
  refine pairZero p wide v hv (fun r hr => annihilates h hg adm sol v.tangent wide ?_ hr
    (v.jet r hr)) hs i
  intro a ha l
  rw [← v.read hg adm sol ha,← p.clock v hv a ha,e]
  exact cross hg adm sol wide p ht j ha l

end Gravity.ClockProbe

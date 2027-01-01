module
public import Gravity.ClockMovingMomentum

/-! Configuration directions in lapse, shift and spatial metric.
The inverse chart is used only near a regular Lorentzian metric. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTranslation
open TorusFrame (Components)
open TorusLocal (Point)
open TorusWave (d Axis)
open Filter Topology
open scoped ContDiff
variable {q e u v : Components} {A S : Components → ℝ}
  {x y z : ℝ → Components} {p a b : Point} {B : ℝ}
open TorusCoordinates (Mat)
open TorusADM (Split Shift Spatial space)
open TorusTranslationForm (encode smoothShift)
open TorusJetDensity (base unpack)
open TorusCotangent (shift)
open TorusDensitized (H entry)
open TorusLocal (metric)
open HarmonicJets (Index Vec)
open scoped Matrix.Norms.Operator Matrix
variable {N : ℝ} {β : Shift}
open TorusParseval (Torus volume48 K Component)
open TorusModes (Phase symplectic lower)
open TorusTail (smoother)
open ClockLocal (site line)
open TorusGenerator (axis)
open TorusCoefficients (order)
open MeasureTheory Set
variable {s : ℕ} (h : 6 ≤ s) {P U W : Phase}
open ClockSlice (valid)
variable {h : 6 ≤ s}
open TorusContinuous (asZero)
open TorusBessel (add)
open TorusSynthesis (lowerZero)
open scoped RealInnerProductSpace
open ClockADM (assemble vertical row spatial readLapse)
open TorusCotangent (readShift lift)
open TorusADMOpen (lapse)
open TorusDensitized (entry)
open TorusTranslationForm (smoothSpace)

abbrev Data := Spatial × ℝ × Shift

def assembleAt (x : Data) := assemble x.1 x.2.1 x.2.2

def data (q : Components) : Data :=
  (space (metric q),lapse (metric q),shift (metric q))

def direction (q : Components) (w : Data) :=
  encode (fderiv ℝ assembleAt (data q) w)

def time (f : Vec) : Data := (0,f 0,spatial f)
def spaceStep (Y : Spatial) : Data := (Y,0,0)

theorem smoothAssembly : ContDiff ℝ ∞ assembleAt := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have c (i j : Axis) : ContDiffAt ℝ ∞ (fun y : Data => y.1 i j) x :=
    (GraphLog.entry i j).contDiff.contDiffAt.comp x contDiffAt_fst
  have u (i : Axis) : ContDiffAt ℝ ∞ (fun y : Data => y.2.2 i) x := by fun_prop
  have b (i : Axis) : ContDiffAt ℝ ∞ (fun y : Data => (y.1 *ᵥ y.2.2) i) x :=
    ContDiffAt.sum (s := Finset.univ) fun j _ => (c i j).mul (u j)
  apply GraphCoordinates.matrix
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · change ContDiffAt ℝ ∞ (fun y : Data => -(y.2.1^2) + ∑ k, y.2.2 k * (y.1 *ᵥ y.2.2) k) x
    exact ContDiffAt.add (by fun_prop) (ContDiffAt.sum fun k _ => (u k).mul (b k))
  · exact b _
  · exact b _
  exact c _ _

theorem smoothData (k : Domain q) : ContDiffAt ℝ ∞ data q := by
  obtain ⟨_,_,a⟩ := k
  exact (smoothSpace.comp smoothMetric).contDiffAt.prodMk
    (((ClockADM.smoothLapse a).comp q smoothMetric.contDiffAt).prodMk
      ((smoothShift a.positive.isUnit).comp q smoothMetric.contDiffAt))

theorem smoothDirection (k : Domain q) (w : Data) :
    ContDiffAt ℝ ∞ (fun y => direction y w) q :=
  encode.contDiff.contDiffAt.comp q
    (((smoothAssembly.contDiffAt.fderiv_right (m := ∞) (by simp)).comp q
      (smoothData k)).clm_apply contDiffAt_const)

theorem near (k : Domain q) : ∀ᶠ y in 𝓝 q, Domain y := by
  obtain ⟨_,_,a⟩ := k
  filter_upwards [smoothMetric.continuous.continuousAt.eventually (TorusADMOpen.near a)] with y hy
  exact ⟨_,_,hy (by ext i j; exact TorusTetrad.symmetry y _ _)⟩

theorem recover (k : Domain q) : assembleAt (data q) = metric q := by
  obtain ⟨_,_,a⟩ := k
  rw [assembleAt,data]
  dsimp only
  rw [readLapse a,readShift a]
  exact ClockADM.same a (TorusTetrad.symmetry _)

theorem timeSymm (f : Vec) : (time f).1.IsSymm := by
  change (0 : Spatial).IsSymm
  rfl

theorem assembleSymmetric {x : Data} (s : x.1.IsSymm) : (assembleAt x).IsSymm := by
  ext i j
  exact TorusCauchy.blockSym _ _ (fun i j => s.apply j i) _ _

end Gravity.ClockTranslation

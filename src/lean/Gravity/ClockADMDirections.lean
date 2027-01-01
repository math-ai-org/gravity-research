module
public import Gravity.ClockADMCommutation

/-! Coordinate directions for the clock and for the six spatial
metric components, in the same normalization as the canonical readout. -/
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

theorem assemblyRate (x v : Data) :
    HasDerivAt (fun r : ℝ => assembleAt (x+r • v)) (fderiv ℝ assembleAt x v) 0 :=
  (smoothAssembly.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (ClockSpatial.affine x v) (by simp)

theorem clockDirection (k : Domain q) (f : Vec) :
    direction q (time f) = encode (vertical (metric q) (row (metric q) f)) := by
  obtain ⟨N,β,a⟩ := k
  unfold direction
  congr 1
  ext i j
  have l := (entry i j).hasFDerivAt.comp_hasDerivAt 0 (assemblyRate (data q) (time f))
  apply l.unique
  simpa only [Function.comp_def,assembleAt,data,time,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_zero,add_zero,readLapse a,readShift a] using!
    ClockADM.direction a (TorusTetrad.symmetry q) f i j

theorem liftBlock {Y : Spatial} (y : Y.IsSymm) (β : Shift) :
    lift β Y = TorusCauchy.block (β ⬝ᵥ Y *ᵥ β) (Y *ᵥ β) Y := by
  ext i j
  rw [lift,Matrix.mul_assoc]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [TorusCauchy.block,Matrix.mul_apply,TorusCotangent.axes,Matrix.one_apply,
      Matrix.mulVec,dotProduct,Function.swap]
  rename_i j
  exact Finset.sum_congr rfl fun i _ => by rw [y.apply,mul_comm]

theorem spatialLine (x : Data) {Y : Spatial} (y : Y.IsSymm) (r : ℝ) :
    assembleAt (x+r • spaceStep Y) = assembleAt x + r • lift x.2.2 Y := by
  rw [liftBlock y]
  simp only [assembleAt,spaceStep,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero,assemble,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [TorusCauchy.block,add_assoc]

theorem spaceDirection (q : Components) {Y : Spatial} (y : Y.IsSymm) :
    direction q (spaceStep Y) = encode (lift (shift (metric q)) Y) := by
  have c := assemblyRate (data q) (spaceStep Y)
  simp only [spatialLine _ y] at c
  exact congrArg encode (c.unique (ClockSpatial.affine _ _))

theorem spatialSym {Y : Spatial} (y : Y.IsSymm) (β : Shift) : (lift β Y).IsSymm := by
  rw [liftBlock y]
  exact TorusConnection.transpose (TorusCauchy.blockSym _ _ (fun i j => y.apply j i))

end Gravity.ClockTranslation

module
public import Gravity.ClockADMChart

/-! The coordinate frame commutes. Its differential is obtained
from a local right inverse and symmetry of the second derivative. -/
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

def curve (q : Components) (w : Data) (r : ℝ) :=
  q + encode (assembleAt (data q + r • w) - metric q)

theorem start (k : Domain q) (w : Data) : curve q w 0 = q := by
  simp [curve,recover k]

theorem derivative (q : Components) (w : Data) :
    HasDerivAt (curve q w) (direction q w) 0 := by
  have a := (smoothAssembly.differentiable (by simp) (data q)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (ClockSpatial.affine (data q) w) (by simp)
  exact (encode.hasFDerivAt.comp_hasDerivAt 0 (a.sub_const (metric q))).const_add q

theorem mapped (k : Domain q) {w : Data} (s : w.1.IsSymm) (r : ℝ) :
    metric (curve q w r) = assembleAt (data q + r • w) := by
  have g : (metric q).IsSymm := TorusConnection.transpose (TorusTetrad.symmetry _)
  have v : (data q).1.IsSymm := by
    obtain ⟨_,_,a⟩ := k
    exact a.positive.isHermitian.isSymm
  have c : (data q + r • w).1.IsSymm := by
    change ((data q).1 + r • w.1)ᵀ = _
    rw [Matrix.transpose_add,Matrix.transpose_smul,v.eq,s.eq]; rfl
  have b : (assembleAt (data q + r • w) - metric q).IsSymm :=
    (assembleSymmetric c).sub g
  change TorusBasis.flat + unpack (q + encode (assembleAt (data q + r • w) - metric q)) = _
  rw [map_add,TorusPhysicalMomentum.inverseEncode b,← add_assoc]
  change metric q + _ = _
  abel

theorem inverse (k : Domain q) {w : Data} (s : w.1.IsSymm) :
    (data ∘ curve q w) =ᶠ[𝓝 (0:ℝ)] fun r => data q + r • w := by
  have c := (derivative q w).continuousAt
  have l : ∀ᶠ r in 𝓝 (0:ℝ), Domain (curve q w r) := c.eventually (by rw [start k]; exact near k)
  have n : 0 < (data q).2.1 := by
    obtain ⟨_,_,a⟩ := k
    change 0 < lapse (metric q)
    rw [readLapse a]; exact a.lapse
  have a : Continuous (fun r : ℝ => (data q + r • w).2.1) := by fun_prop
  filter_upwards [l,a.continuousAt.eventually (lt_mem_nhds (show 0 < (data q + (0:ℝ) • w).2.1 by
    simpa using n))] with r hr hp
  let y := data q + r • w
  obtain ⟨_,_,b⟩ := hr
  rw [mapped k s] at b
  have d : Split (assembleAt y) y.2.1 y.2.2 := ⟨hp,b.positive,fun _ => rfl,rfl⟩
  simp only [Function.comp_apply,data,mapped k s]
  change (space (assembleAt y),lapse (assembleAt y),shift (assembleAt y)) = y
  rw [readLapse d,readShift d]
  rfl

theorem recoverDirection (k : Domain q) {w : Data} (s : w.1.IsSymm) :
    fderiv ℝ data q (direction q w) = w := by
  have a := ((smoothData k).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (derivative q w) (start k w).symm
  exact a.unique ((ClockSpatial.affine (data q) w).congr_of_eventuallyEq (inverse k s))

theorem commute (k : Domain q) {w y : Data} (s : w.1.IsSymm) (b : y.1.IsSymm) :
    fderiv ℝ (fun x => direction x w) q (direction q y) =
      fderiv ℝ (fun x => direction x y) q (direction q w) := by
  have e (v u : Data) (l : u.1.IsSymm) :
      fderiv ℝ (fun x => direction x v) q (direction q u) =
      encode (fderiv ℝ (fderiv ℝ assembleAt) (data q) u v) := by
    have a := ((smoothData k).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (ClockSpatial.affine q (direction q u)) (by simp)
    erw [recoverDirection k l] at a
    have m := ((smoothAssembly.contDiffAt.fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp) (x := data q)).hasFDerivAt.comp_hasDerivAt_of_eq 0 a (by simp)
    have f := m.clm_apply (hasDerivAt_const (0:ℝ) v)
    simp only [map_zero,add_zero] at f
    have r := encode.hasFDerivAt.comp_hasDerivAt 0 f
    exact (((smoothDirection k v).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (ClockSpatial.affine q (direction q u)) (by simp)).unique r
  rw [e w y b,e y w s]
  exact congrArg encode (smoothAssembly.contDiffAt.isSymmSndFDerivAt (by simp) y w)

end Gravity.ClockTranslation

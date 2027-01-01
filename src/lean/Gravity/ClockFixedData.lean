module
public import Gravity.ClockMomentumResponse

/-! The clock direction fixes the intrinsic geometry, scalar and
both physical momenta to first order. No constraints are imposed here. -/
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
open ClockProbe (probe)
open ClockLocal (unit)
open TorusCoefficients (average)
open TorusComposition (compose)
variable {w : Data} {j : K × Index}
open ClockSpatial (probeField probeSmooth)
open TorusSpacetime (state)
open TorusChain (position)
open ClockLocal (Q pi pφ mixed)
open ClockSlice (phaseData)
variable (k : valid (order h) P) (g : Generates h B P U j)

theorem siteLine (h : 6 ≤ s) (P U : Phase) (z : Torus) (r : ℝ) :
    site h (P+r • U) z = site h P z + r • site h U z := by
  rw [map_add,map_smul];rfl

theorem scalarDirection (k : Domain q) (w : Data) :
    vary w q (Pi.single 10 1) = 0 := by
  let e : Components := Pi.single 10 1
  have d := ((smoothDirection k w).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (ClockSpatial.affine q e) (by simp)
  apply d.unique
  apply (hasDerivAt_const (0:ℝ) (direction q w)).congr_of_eventuallyEq
  filter_upwards with r
  have l : metric (q+r • e) = metric q := by
    change TorusBasis.flat + unpack (q+r • Pi.single 10 1) = _
    rw [map_add,map_smul,invisible,smul_zero,add_zero]; rfl
  simp only [Function.comp_apply,direction,data,l]

theorem around (k : Domain (coords p)) (a : Point) :
    ∀ᶠ r : ℝ in 𝓝 0, Domain (coords (p+r • a)) :=
  (ClockSpatial.affine (coords p) (coords a)).continuousAt.eventually (by simpa using near k)

include k g

theorem fixedQ (z : Torus) (r : ℝ) : Q (site h (P+r • U) z) = Q (site h P z) := by
  have l := positionLaw k g z
  rw [clockDirection (q := value h P z) (k z)] at l
  rw [siteLine]
  change space (TorusBasis.flat + unpack (value h P z + r • value h U z)) = _
  rw [l,map_add,map_smul,map_smul,
    TorusPhysicalMomentum.inverseEncode (ClockADM.verticalSym (TorusTetrad.symmetry _) _)]
  ext i j
  simp only [Q,base,space,Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,
    row,ClockADM.component (TorusTetrad.symmetry _),Fin.succ_ne_zero,ite_false,
    smul_zero,add_zero]
  rfl

theorem fixedScalar (z : Torus) (r : ℝ) :
    value h (P+r • U) z 10 = value h P z 10 := by
  have l : value h U z 10 = 0 := by
    rw [positionLaw k g z,clockDirection (q := value h P z) (k z),Pi.smul_apply]
    exact smul_zero _
  change coords (site h (P+r • U) z) 10 = _
  rw [siteLine]
  change value h P z 10 + r • value h U z 10 = _
  rw [l,smul_zero,add_zero]

theorem fixedP (z : Torus) (r : ℝ) : pφ (site h (P+r • U) z) = pφ (site h P z) := by
  have m : Domain (coords (site h P z)) := k z
  have a := responseLaw k g z (Pi.single 10 1)
  rw [response,correction,scalarDirection (q := value h P z) m] at a
  have l : translated B (site h P z) 0 = 0 := map_zero (form B _)
  rw [l,mul_zero,add_zero] at a
  have e := translate m B (site h U z) (Pi.single 10 1)
  rw [a] at e
  have f : HasDerivAt (fun r : ℝ => (site h P z + r • site h U z) none 10) 0 0 :=
    e.congr_of_eventuallyEq ((around m (site h U z)).mono fun _ d => (scalar d B).symm)
  have b := f.unique (hasDerivAt_pi.mp (ClockSpatial.affine (site h P z none) (site h U z none)) 10)
  rw [siteLine]
  change site h P z none 10 + r • site h U z none 10 = _
  rw [← b,smul_zero,add_zero]
  rfl

theorem fixedPi (z : Torus) :
    HasDerivAt (fun r : ℝ => pi B (site h (P+r • U) z)) 0 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have m : Domain (coords (site h P z)) := k z
  let w := spaceStep (GraphSites.sym (Pi.single i 1))
  have y : w.1.IsSymm := GraphSites.symmetric _
  have l := rateLaw m B (site h U z) w
  rw [stationary k g z y] at l
  apply l.congr_of_eventuallyEq
  filter_upwards [around m (site h U z)] with r hr
  rw [siteLine]
  exact (spatialComponent hr B i).symm

theorem fixedClock (z : Torus) (f : Vec) :
    fderiv ℝ (ClockLocal.clock B f) (site h P z) (site h U z) = 0 :=
  (clockRate (p := site h P z) (k z) B _ _).trans (stationary k g z (timeSymm f))

end Gravity.ClockTranslation

module
public import Gravity.ClockGaugeAction

/-! Momentum-only Fourier probes determine the configuration
part of the Hamiltonian vector field of the actual clock. -/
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

def sample (s : ℕ) (k : K) (v : Components) :=
  state s (fun _ => probeField k v) 0

def momentumTest (s : ℕ) (k : K) (v : Components) : Phase :=
  WithLp.toLp 2 (0,lower 1 (sample s k v))

def positionTest (s : ℕ) (k : K) (v : Components) : Phase :=
  WithLp.toLp 2 (sample s k v,0)

theorem sampleValue (h : 6 ≤ s) (k : K) (v : Components) (z : Torus) :
    position (order h) (sample s k v) z = probe k z • v := by
  rw [sample,TorusSpacetime.original (order h) (probeSmooth k v) (mem_univ _)]
  rfl

theorem testValue (h : 6 ≤ s) (k : K) (v : Components) (z : Torus) :
    value h (positionTest s k v) z = probe k z • v := sampleValue h k v z

theorem testMomentum (h : 6 ≤ s) (k : K) (v : Components) (z : Torus) (a : Components) :
    delta B p (site h (momentumTest s k v) z) a = probe k z * (v ⬝ᵥ a) := by
  have c : coords (site h (momentumTest s k v) z) = 0 := by
    change position (order h) 0 z = 0
    rw [map_zero]; rfl
  have b (i) : grad (site h (momentumTest s k v) z) i = 0 := by
    change TorusContinuous.realize (order h) (TorusGradient.gradient i 0) z = 0
    rw [map_zero,map_zero]; rfl
  have e : site h (momentumTest s k v) z none = probe k z • v := sampleValue h k v z
  simp only [delta,c,b,e,change,increment,map_zero,zero_apply,
    zero_mul,mul_zero,add_zero,sub_zero,Finset.sum_const_zero,smul_dotProduct,smul_eq_mul]

theorem momentumRate (h : 6 ≤ s) (k : K) (v : Components) (z : Torus) (w : Data) :
    rate B w p (site h (momentumTest s k v) z) =
      probe k z * (v ⬝ᵥ direction (coords p) w) := by
  have c : coords (site h (momentumTest s k v) z) = 0 := by
    change position (order h) 0 z = 0
    rw [map_zero]; rfl
  rw [rate,testMomentum,c,map_zero]
  change _ + form B p 0 = _
  rw [map_zero,add_zero]

theorem positionLaw (k : valid (order h) P) (a : Generates h B P U j) (z : Torus) :
    value h U z = probe j.1 z • direction (value h P z) (time (unit j.2)) := by
  let w := time (unit j.2)
  have c : Continuous (fun y => direction (value h P y) w) :=
    continuous_iff_continuousAt.mpr fun y =>
      (smoothDirection (q := value h P y) (k y) w).continuousAt.comp (cont h P).continuousAt
  funext i
  let v : Components := Pi.single i 1
  have e (b : Components) : v ⬝ᵥ b = b i := by simp [v]
  have l : Continuous (fun y => value h U y i - probe j.1 y * direction (value h P y) w i) :=
    ((continuous_apply _).comp (cont h U)).sub
      ((ClockLocal.profile j.1).continuous.mul ((continuous_apply _).comp c))
  apply sub_eq_zero.mp
  apply ClockProbe.separate l _ z
  intro m
  let W := momentumTest s m v
  have n : (∫ y, site h U y none ⬝ᵥ value h W y ∂volume48) = 0 := by
    have g (y) : value h W y = 0 := by
      change position (order h) 0 y = 0
      rw [map_zero]; rfl
    simp [g]
  have d := a W
  change TorusModes.pair 0 (lower s W.snd) (lower 1 (lower s U.fst)) -
    TorusModes.pair 0 (lower s U.snd) (lower 1 (lower s W.fst)) = _ at d
  rw [work h,work h,n,sub_zero,action k] at d
  have l₁ : Continuous (fun y => probe m y * value h U y i) :=
    (ClockLocal.profile m).continuous.mul ((continuous_apply _).comp (cont h U))
  have l₂ : Continuous (fun y => probe m y * (probe j.1 y * direction (value h P y) w i)) :=
    (ClockLocal.profile m).continuous.mul
      ((ClockLocal.profile j.1).continuous.mul ((continuous_apply _).comp c))
  simp only [mul_sub]
  rw [integral_sub (finite l₁) (finite l₂),sub_eq_zero]
  refine Eq.trans (integral_congr_ae ?_) (d.trans (integral_congr_ae ?_))
  · filter_upwards with y
    change _ = position (order h) (sample s m v) y ⬝ᵥ value h U y
    rw [sampleValue h,smul_dotProduct,e,smul_eq_mul]
  filter_upwards with y
  simp only [W,momentumRate h,e,w,value,mul_left_comm]

end Gravity.ClockTranslation

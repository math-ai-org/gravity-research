module
public import Gravity.ClockOneForm

/-! Canonical one-form translated by the variation of
B H⁰⁰ div β, evaluated on an arbitrary configuration direction. -/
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

def density (B : ℝ) (q : Components) := B * H (metric q) 0 0

def drift (i : Axis) (q : Components) := shift (metric q) i

def Domain (q : Components) := ∃ N β, Split (metric q) N β

theorem smoothMetric : ContDiff ℝ ∞ metric := by
  change ContDiff ℝ ∞ (fun v => TorusBasis.flat + unpack v)
  exact contDiff_const.add unpack.contDiff

theorem smoothDensity (h : Domain q) (B : ℝ) : ContDiffAt ℝ ∞ (density B) q := by
  obtain ⟨_,_,a⟩ := h
  have l := TorusDensitized.smooth (TorusCotangent.negative a (TorusTetrad.symmetry _))
  exact contDiffAt_const.mul ((entry 0 0).contDiff.contDiffAt.comp _ (l.comp q smoothMetric.contDiffAt))

theorem smoothDrift (h : Domain q) (i : Axis) : ContDiffAt ℝ ∞ (drift i) q := by
  obtain ⟨_,_,a⟩ := h
  exact contDiffAt_pi.mp ((smoothShift a.positive.isUnit).comp q smoothMetric.contDiffAt) i

def translated (B : ℝ) (p : Point) (v : Components) :=
  p none ⬝ᵥ v - ∑ i, wedge (density B) (drift i) (coords p) v (grad p i)

def delta (B : ℝ) (p a : Point) (v : Components) :=
  a none ⬝ᵥ v - ∑ i, change (density B) (drift i) (coords p) (coords a) v 0
    (grad p i) (grad a i)

theorem translate (k : Domain (coords p)) (B : ℝ) (a : Point) (v : Components) :
    HasDerivAt (fun r : ℝ => translated B (p + r • a) v) (delta B p a v) 0 := by
  have f (i : Axis) :
      HasDerivAt (fun r : ℝ => wedge (density B) (drift i) (coords (p + r • a)) v
        (grad (p + r • a) i)) (change (density B) (drift i) (coords p) (coords a) v 0
          (grad p i) (grad a i)) 0 := by
    let x := fun r : ℝ => coords p + r • coords a
    have x₀ : x 0 = coords p := by simp [x]
    have w : Domain (x 0) := x₀.symm ▸ k
    have m := transport (x := x) (smoothDensity w B) (smoothDrift w i)
      (ClockSpatial.affine (coords p) (coords a)) (hasDerivAt_const (0:ℝ) v)
      (ClockSpatial.affine (grad p i) (grad a i))
    rw [x₀,zero_smul,add_zero] at m
    exact m
  have l : HasDerivAt (fun r : ℝ => (p + r • a) none ⬝ᵥ v) (a none ⬝ᵥ v) 0 :=
    HasDerivAt.fun_sum fun j _ =>
      ((show HasDerivAt (fun r : ℝ => p none j + r * a none j) (a none j) 0 by
        simpa using! ((hasDerivAt_id' (0:ℝ)).mul_const (a none j)).const_add (p none j))).mul_const _
  exact l.sub (HasDerivAt.fun_sum fun i _ => f i)

theorem exchange (k : Domain (coords p)) (B : ℝ) (a b : Point) :
    delta B p a (coords b) - delta B p b (coords a) =
      a none ⬝ᵥ coords b - b none ⬝ᵥ coords a -
      ∑ i, change (density B) (drift i) (coords p) (grad p i)
        (coords b) (grad b i) (coords a) (grad a i) := by
  simp only [delta,fun i => (closed (smoothDensity k B) (smoothDrift k i)
    (grad p i) (coords b) (grad b i) (coords a) (grad a i)).symm,Finset.sum_sub_distrib]
  ring

end Gravity.ClockTranslation

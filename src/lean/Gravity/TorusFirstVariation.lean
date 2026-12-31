module
public import Gravity.TorusEuler

/-! The local Euler–Lagrange operator on the spacetime field. Use
compactness to differentiate its coefficients in the uniform norm. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusFirstVariation
open TorusFrame TorusLocal TorusParseval TorusTetrad TorusSpacetime TorusRegularPath
open TorusComposition TorusGenerator TorusBlocks Filter Set
open TorusWave (Axis d)
open scoped ContDiff Topology

abbrev Covector := Point →L[ℝ] ℝ
abbrev Family := C(Torus,Covector)

def localForm (B : ℝ) (X : TorusSpacetime.Field) (t : ℝ) (z : Torus) :=
  fderiv ℝ (integrand B localFrame) (jet X t z)

def equation (B : ℝ) (X : TorusSpacetime.Field) (t : ℝ) :=
  ∀ (z : Torus) (v : Components),
    deriv (fun r => localForm B X r z (put none v)) t +
      (∑ i : Axis, deriv (fun r : ℝ =>
        localForm B X t (z + TorusShift.displacement (r • axis i)) (put (d i) v)) 0) =
    localForm B X t z (put (some none) v)

def jets (X : TorusSpacetime.Field) (t : ℝ) : TorusLocal.Fields :=
  ⟨jet X t,continuous_pi fun i => by
    rcases i with (_|_|i)
    · exact (fderiv ℝ (shifted X) (t,0) (1,0)).continuous
    · exact (X t).continuous
    · exact (fderiv ℝ (shifted X) (t,0) (0,axis i)).continuous⟩

def form (B : ℝ) (X : TorusSpacetime.Field) (p : SpaceTime) : Family :=
  compose (fderiv ℝ (integrand B localFrame)) (TorusFamilies.shifted (jets X) p)

def base (B : ℝ) (X : TorusSpacetime.Field) (t : ℝ) := form B X (t,0)
def time (B : ℝ) (X : TorusSpacetime.Field) (t : ℝ) := fderiv ℝ (form B X) (t,0) (1,0)
def space (B : ℝ) (X : TorusSpacetime.Field) (t : ℝ) (i : Axis) :=
  fderiv ℝ (form B X) (t,0) (0,axis i)

variable {I : Set ℝ} {X : TorusSpacetime.Field} {t : ℝ} (B : ℝ)

theorem smoothJet (hI : IsOpen I) (h : TorusSpacetime.Smooth I X) :
    TorusFamilies.Smooth I (jets X) := by
  intro r hr
  apply (TorusSpacetime.regular (le_refl 3) (smoothState h 3) r hr).congr_of_eventuallyEq
  filter_upwards [(show ContinuousAt Prod.fst (r,(0:ScalarLocalization.Patch)) from continuousAt_fst)
    (hI.mem_nhds hr)] with p hp
  exact ContinuousMap.ext fun _ => (TorusSpacetime.sampleValue (le_refl 3) h hI hp _).symm

theorem smoothDensity (d : TorusEuler.regular I X) (ht : t ∈ I) (z : Torus) :
    ContDiffAt ℝ ∞ (fderiv ℝ (integrand B localFrame)) (jet X t z) :=
  (TorusSmoothDensity.density B (TorusTetrad.regular (d t ht z)).2).fderiv_right (by simp)

theorem formSmooth (hI : IsOpen I) (h : TorusSpacetime.Smooth I X)
    (d : TorusEuler.regular I X) (ht : t ∈ I) : ContDiffAt ℝ ∞ (form B X) (t,0) := by
  have a (z : Torus) : ContDiffAt ℝ ∞ (fderiv ℝ (integrand B localFrame))
      (TorusFamilies.shifted (jets X) (t,0) z) := by
    rw [TorusFamilies.zero]
    exact smoothDensity B d ht z
  exact (TorusComposition.smooth a).comp _ (smoothJet hI h t ht)

theorem value (d : TorusEuler.regular I X) (ht : t ∈ I) (w : ScalarLocalization.Patch)
    (z : Torus) : form B X (t,w) z = localForm B X t (z + TorusShift.displacement w) :=
  TorusComposition.value (x := TorusFamilies.shifted (jets X) (t,w))
    (fun a => (smoothDensity B d ht (a + TorusShift.displacement w)).continuousAt) z

theorem atZero (d : TorusEuler.regular I X) (ht : t ∈ I) (z : Torus) :
    base B X t z = localForm B X t z := by
  rw [base,value B d ht,show TorusShift.displacement 0 = 0 from rfl,add_zero]

theorem dt (a : ContDiffAt ℝ ∞ (form B X) (t,0)) :
    HasDerivAt (base B X) (time B X t) t := by
  have c := (a.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ScalarLocalization.Patch)))
  exact c

theorem dx (a : ContDiffAt ℝ ∞ (form B X) (t,0)) (i : Axis) :
    HasDerivAt (fun r : ℝ => form B X (t,r • axis i)) (space B X t i) 0 := by
  have c : HasDerivAt (fun r : ℝ => (t,r • axis i)) (0,axis i) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) t).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const (axis i))
  exact (a.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 c (by simp)


def evaluate (z : Torus) (w : Point) : Family →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousMap.evalCLM ℝ z)

theorem pointwise (hI : IsOpen I) (h : TorusSpacetime.Smooth I X)
    (g : TorusEuler.regular I X) (ht : t ∈ I) (eq : equation B X t)
    (z : Torus) (v : Components) :
    time B X t z (put none v) + ∑ i, space B X t i z (put (d i) v) =
      base B X t z (put (some none) v) := by
  have a := formSmooth B hI h g ht
  have b : HasDerivAt (fun r => localForm B X r z (put none v))
      (time B X t z (put none v)) t := by
    have u := (evaluate z (put none v)).hasFDerivAt.comp_hasDerivAt (F := Family) (E := ℝ) (𝕜 := ℝ) t (dt B a)
    apply u.congr_of_eventuallyEq
    filter_upwards [hI.mem_nhds ht] with r hr
    rw [← atZero B g hr]
    rfl
  have c (i : Axis) : HasDerivAt (fun r : ℝ =>
      localForm B X t (z + TorusShift.displacement (r • axis i)) (put (d i) v))
      (space B X t i z (put (d i) v)) 0 := by
    have u := (evaluate z (put (d i) v)).hasFDerivAt.comp_hasDerivAt (F := Family) (E := ℝ) (𝕜 := ℝ) 0 (dx B a i)
    apply u.congr_of_eventuallyEq
    filter_upwards with r
    rw [← value B g ht]
    rfl
  simpa only [b.deriv,fun i => (c i).deriv,atZero B g ht] using eq z v
end Gravity.TorusFirstVariation

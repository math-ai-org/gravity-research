module
public import Gravity.TorusSmoothDensity

/-! Obtain the moving coefficient fields from the same pointwise
function of the first jet. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusFamilies
open TorusParseval TorusLocal TorusMultiplication TorusShift TorusWaveOrbit
open TorusBlocks TorusGraph TorusCoordinates TorusMaterial TorusPointHessian
open TorusFrame Filter
open ScalarLocalization (Patch)
open scoped ContDiff Topology

def shifted (v : ℝ → TorusLocal.Fields) (p : ℝ × Patch) : TorusLocal.Fields :=
  ⟨fun z => v p.1 (z + displacement p.2),by fun_prop⟩

def Smooth (I : Set ℝ) (v : ℝ → TorusLocal.Fields) :=
  ∀ t ∈ I, ContDiffAt ℝ ∞ (shifted v) (t,0)

theorem zero (v : ℝ → TorusLocal.Fields) (t : ℝ) : shifted v (t,0) = v t := by
  apply ContinuousMap.ext
  intro z
  change v t (z + displacement 0) = v t z
  rw [show displacement 0 = 0 from rfl,add_zero]

variable {I : Set ℝ} {v : ℝ → TorusLocal.Fields} {m : ℝ → MatrixField}

theorem regular (h : Smooth I v) (f : Point → Components →L[ℝ] Components)
    (df : ∀ t ∈ I, ∀ z, ContDiffAt ℝ ∞ f (v t z))
    (eq : ∀ t ∈ I, ∀ᶠ r in 𝓝 t, ∀ z, m r z = f (v r z)) :
    RegularField I m ∞ := by
  intro t ht
  have d (z : Torus) : ContDiffAt ℝ ∞ f (shifted v (t,0) z) := by rw [zero]; exact df t ht z
  have loc := TorusComposition.near (fun z => (d z).of_le (by simp))
  apply ((TorusComposition.smooth d).comp _ (h t ht)).congr_of_eventuallyEq
  filter_upwards [(h t ht).continuousAt.eventually loc,
    (show Tendsto Prod.fst (𝓝 (t,(0:Patch))) (𝓝 t) from continuousAt_fst).eventually
      (eq t ht)] with p hp ep
  apply ContinuousMap.ext
  intro z
  rw [Function.comp_apply,TorusComposition.value (fun a => (hp a).continuousAt)]
  exact ep _

theorem scalar (h : Smooth I v) (f : Point → ℝ)
    (df : ∀ t ∈ I, ∀ z, ContDiffAt ℝ ∞ f (v t z))
    (eq : ∀ t ∈ I, ∀ᶠ r in 𝓝 t, ∀ z, m r z = f (v r z) • ContinuousLinearMap.id ℝ Components) :
    RegularField I m ∞ :=
  regular h (fun x => f x • ContinuousLinearMap.id ℝ Components)
    (fun t ht z => (df t ht z).smul contDiffAt_const) eq

theorem elements {B : ℝ} {e : Components → Tetrad} (h : Smooth I v)
    (df : ∀ t ∈ I, ∀ z, TorusSmoothDensity.SmoothAt e (v t z (some none)))
    (i j : Slot)
    (eq : ∀ t ∈ I, ∀ᶠ r in 𝓝 t, ∀ z, m r z = TorusBlocks.extract i j
      (TorusDensityHessian.Hessian B e (v r z))) : RegularField I m ∞ := by
  apply regular h (fun p => TorusBlocks.extract i j (TorusDensityHessian.Hessian B e p)) _ eq
  intro t ht z
  have c : ContDiff ℝ ∞ (TorusBlocks.extract i j) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Form) (F := Components →L[ℝ] Components) _
  exact c.contDiffAt.comp _ (TorusSmoothDensity.hessian B (df t ht z))

theorem entries {B : ℝ} {e : Components → Tetrad} (h : Smooth I v)
    (df : ∀ t ∈ I, ∀ z, TorusSmoothDensity.SmoothAt e (v t z (some none)))
    {a : ℝ → Chart} (ea : ∀ t ∈ I, ∀ᶠ r in 𝓝 t, ∀ z,
      (a r).e z = e (v r z (some none)) ∧ TorusSmoothDensity.SmoothAt e (v r z (some none)))
    (i j : Column) :
    RegularField I (fun t => matrix (a t) B (column (a t) (number i)) (column (a t) (number j))) ∞ := by
  apply elements (B := B) h df (index i) (index j)
  intro t ht
  filter_upwards [ea t ht] with r hr
  intro z
  apply ContinuousLinearMap.ext
  intro u
  apply TorusMaterial.separate
  intro w
  change ∑ l, point B ((a r).e z) (cov ((a r).e z) i) (cov ((a r).e z) j) u l * w l = _
  rw [TorusMaterial.test,TorusBlocks.test,(hr z).1]
  exact (derivativeBlock (((TorusSmoothDensity.density B (hr z).2).of_le (by simp)) :
    ContDiffAt ℝ 2 (integrand B e) (v r z)) i j u w).symm


theorem density {B : ℝ} {e : Components → Tetrad} (h : Smooth I v)
    {a : ℝ → Chart} (ea : ∀ t ∈ I, ∀ᶠ r in 𝓝 t, ∀ z,
      (a r).e z = e (v r z (some none)) ∧ TorusSmoothDensity.SmoothAt e (v r z (some none)))
    {f : ℝ → Family} (ef : ∀ t ∈ I, ∀ᶠ r in 𝓝 t, ∀ z,
      f r z = TorusDensityHessian.Hessian B e (v r z)) :
    TorusSecond.SmoothDensity I a B (fun t => potential (f t)) := by
  have df (t : ℝ) (ht : t ∈ I) (z : Torus) : TorusSmoothDensity.SmoothAt e (v t z (some none)) :=
    ((ea t ht).self_of_nhds z).2
  have dt (t : ℝ) (ht : t ∈ I) (z : Torus) :
      HarmonicSymbol.squared (time (e (v t z (some none)))) < 0 := by
    rw [← ((ea t ht).self_of_nhds z).1]
    exact (a t).timelike z
  have p := entries (B := B) h df ea
  have q (i j : Slot) : RegularField I (fun t => block (f t) i j) ∞ := by
    apply elements (B := B) h df i j
    intro t ht
    filter_upwards [ef t ht] with r hr
    intro z
    exact congrArg (TorusBlocks.extract i j) (hr z)
  refine ⟨⟨?_,p none none,?_,fun i => p none (some i),?_⟩,
    fun i => p (some i) none,fun i j => p (some i) (some j),
    (q none (some none)).lift,fun i => (q (TorusWave.d i) (some none)).lift,
    TorusRows.smoothJoin (fun t j => operator (block (f t) (some none) j))
      (fun j => (q (some none) j).lift)⟩
  · apply scalar h (fun x => HarmonicCone.lapse (time (e (x (some none)))))
      (fun t ht z => TorusSmoothDensity.lapse (df t ht z) (dt t ht z))
    intro t ht
    filter_upwards [ea t ht] with r hr
    intro z
    rw [← (hr z).1]
    rfl
  · intro i
    apply scalar h (fun x => HarmonicCone.shift (time (e (x (some none))))
      (cov (e (x (some none))) (some i)))
      (fun t ht z => TorusSmoothDensity.shift (df t ht z) (dt t ht z) i)
    intro t ht
    filter_upwards [ea t ht] with r hr
    intro z
    rw [← (hr z).1]
    rfl
  · intro i j
    apply scalar h (fun x => HarmonicCone.inverse (time (e (x (some none))))
      (cov (e (x (some none))) (some i)) (cov (e (x (some none))) (some j)))
      (fun t ht z => TorusSmoothDensity.spatial (df t ht z) (dt t ht z) i j)
    intro t ht
    filter_upwards [ea t ht] with r hr
    intro z
    rw [← (hr z).1]
    rfl

end Gravity.TorusFamilies

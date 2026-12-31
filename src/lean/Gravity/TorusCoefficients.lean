module
public import Gravity.TorusResponse
public import Gravity.TorusCovectors
public import Gravity.TorusLocalAtlas

/-! The three coefficients of the spatially integrated harmonic Lagrangian.
The velocity blocks can be evaluated at any jet with the given field slot. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusCoefficients
open TorusModes TorusFrame TorusGradient TorusParseval TorusLocal TorusChain
open TorusCoordinates TorusPointHessian TorusSmoothDensity TorusResponse MeasureTheory
open TorusWave (Axis)
open scoped ContDiff

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure volume48 :=
  inferInstanceAs (IsProbabilityMeasure (volume : Measure Torus))

theorem integrable (f : C(Torus,ℝ)) : Integrable f volume48 :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

def average : C(Torus,ℝ) →L[ℝ] ℝ :=
  let L : C(Torus,ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ z, f z ∂volume48
    map_add' := fun f g => integral_add (integrable f) (integrable g)
    map_smul' := fun c f => integral_smul c f }
  L.mkContinuous 1 fun f => by
    change ‖∫ z, f z ∂volume48‖ ≤ 1 * ‖f‖
    simpa using norm_integral_le_of_norm_le_const (μ := volume48)
      (Filter.Eventually.of_forall fun z => f.norm_coe_le_norm z)

variable (B : ℝ) {e : Components → Tetrad} {v : Components}

def block (B : ℝ) (e : Components → Tetrad) (j : Column) (v : Components) :=
  TorusBlocks.extract none (index j) (TorusDensityHessian.Hessian B e (fun _ => v))

theorem blockSmooth (j : Column) (h : SmoothAt e v) :
    ContDiffAt ℝ ∞ (block B e j) v := by
  have p : ContDiffAt ℝ ∞ (fun w : Components => fun _ : TorusGraph.Slot => w) v := by fun_prop
  have d := (hessian B (x := fun _ => v) h).comp v p
  have L : ContDiff ℝ ∞ (TorusBlocks.extract none (index j)) :=
    by fun_prop
  exact L.contDiffAt.comp v d

theorem blockValue (j : Column) (h : SmoothAt e v) :
    block B e j v = TorusMaterial.point B (e v) (time (e v)) (cov (e v) j) := by
  apply ContinuousLinearMap.ext
  intro u
  apply TorusMaterial.separate
  intro w
  rw [block,TorusBlocks.test,TorusMaterial.test]
  exact derivativeBlock (x := fun _ => v)
    ((TorusSmoothDensity.density B h).of_le (by simp)) none j u w

variable {s : ℕ} (hs : 6 ≤ s)

theorem order {s : ℕ} (_h : 6 ≤ s) : 3 ≤ s := le_trans (by decide : 3 ≤ 6) _h

def rest (hs : 3 ≤ s) : H →L[ℝ] TorusLocal.Fields :=
  (sample hs).comp (.inl ℝ H H)

def coefficients (e : Components → Tetrad) : TorusLegendre.Coefficients where
  kinetic := lift hs (block B e none)
  mixed q := ∑ i, lift hs (block B e (some i)) q (gradient i q)
  static q := average (TorusComposition.compose (integrand B e) (rest (order hs) q))

variable {q : H}

def Regular (hs : 3 ≤ s) (e : Components → Tetrad) (q : H) :=
  ∀ z, SmoothAt e (position hs q z)

theorem smooth (h : Regular (order hs) e q) :
    ContDiffAt ℝ ∞ (coefficients B hs e).kinetic q ∧
    ContDiffAt ℝ ∞ (coefficients B hs e).mixed q ∧
    ContDiffAt ℝ ∞ (coefficients B hs e).static q := by
  have a (j : Column) : onField hs (block B e j) q := fun z => blockSmooth B j (h z)
  have c (z : Torus) : ContDiffAt ℝ ∞ (integrand B e) (rest (order hs) q z) :=
    TorusSmoothDensity.density B (h z)
  unfold coefficients
  exact ⟨(lifted hs (a none)).1,ContDiffAt.sum (s := Finset.univ) fun i _ =>
    (lifted hs (a (some i))).1.clm_apply (gradient i).contDiff.contDiffAt,
    average.contDiff.contDiffAt.comp q ((TorusComposition.smooth c).comp q
      (rest (order hs)).contDiff.contDiffAt)⟩


def frames (hs : 3 ≤ s) (e : Components → Tetrad) (q : H) (z : Torus) :=
  e (position hs q z)

def bg (hs : 3 ≤ s) (e : Components → Tetrad) (q : H) :=
  TorusDensity.background s q (frames hs e q)

theorem pointwise (h : Regular (order hs) e q) (j : Column) (v : H) :
    ∀ᵐ z ∂volume48, read s (lift hs (block B e j) q v) z =
      let r := frames (order hs) e q z
      TorusMaterial.point B r (time r) (cov r j) (read s v z) := by
  have a : onField hs (block B e j) q := fun z => blockSmooth B j (h z)
  filter_upwards [(lifted hs a).2 v] with z eq
  rw [eq,blockValue B j (h z)]
  rfl

theorem kinetic (h : Regular (order hs) e q) (u : H) :
    cotangent (bg (order hs) e q).basis s ((coefficients B hs e).kinetic q u) =ᵐ[volume48]
      TorusDensity.kinetic s (bg (order hs) e q) B u := by
  filter_upwards [pointwise B hs h none u] with z hz
  change covector _ (read s (lift hs (block B e none) q u) z) = _
  rw [hz]
  exact TorusCovectors.kinetic B _ _

theorem mixed (h : Regular (order hs) e q) :
    cotangent (bg (order hs) e q).basis s ((coefficients B hs e).mixed q) =ᵐ[volume48]
      TorusDensity.mixed (bg (order hs) e q) B := by
  let f := fun i => lift hs (block B e (some i)) q (gradient i q)
  filter_upwards [TorusEncoding.readSum s Finset.univ f,
    ae_all_iff.mpr (fun i => pointwise B hs h (some i) (gradient i q))] with z a b
  change covector _ (read s (∑ i, f i) z) = _
  rw [a]
  simp only [f,b]
  exact TorusCovectors.mixed B (frames (order hs) e q z) (fun i => read s (gradient i q) z)

theorem static (h : Regular (order hs) e q) :
    Integrable (TorusDensity.static (bg (order hs) e q) B) volume48 ∧
    (coefficients B hs e).static q = ∫ z, TorusDensity.static (bg (order hs) e q) B z ∂volume48 := by
  let f := TorusComposition.compose (integrand B e) (rest (order hs) q)
  have c (z : Torus) : ContinuousAt (integrand B e) (rest (order hs) q z) :=
    (TorusSmoothDensity.density B (h z)).continuousAt
  have eq : ⇑f =ᵐ[volume48] TorusDensity.static (bg (order hs) e q) B := by
    filter_upwards [ae_all_iff.mpr (sampleValue (order hs) (q,0))] with z a
    rw [show f z = _ from TorusComposition.value c z]
    have g (i : Axis) : rest (order hs) q z (TorusWave.d i) = read s (gradient i q) z :=
      a (TorusWave.d i)
    have t : rest (order hs) q z none = 0 := by
      change TorusContinuous.realize (order hs) 0 z = 0
      rw [map_zero]
      rfl
    simp only [integrand,TorusLocal.density,g,t,map_zero,add_zero]
    rfl
  exact ⟨(integrable f).congr eq,integral_congr_ae eq⟩

theorem surjective (nz : B ≠ 0) (h : Regular (order hs) e q)
    (t : ∀ z, HarmonicSymbol.squared (time (frames (order hs) e q z)) < 0) :
    Function.Surjective ((coefficients B hs e).kinetic q) := by
  apply TorusResponse.onto hs (F := block B e none) (q := q) (fun z => blockSmooth B none (h z))
  intro z
  rw [blockValue B none (h z)]
  exact TorusMaterial.kinetic nz _ (t z)

theorem representation (nz : B ≠ 0) (h : Regular (order hs) e q)
    (t : ∀ z, HarmonicSymbol.squared (time (frames (order hs) e q z)) < 0) :
    TorusDensity.Representation s (coefficients B hs e) B q (bg (order hs) e q) := by
  let F := bg (order hs) e q
  let C := coefficients B hs e
  have vol (z) : 0 < F.volume z := TorusCoordinates.volume (frames (order hs) e q z)
  refine ⟨vol,t,kinetic B hs h,mixed B hs h,static B hs h,?_⟩
  intro p
  obtain ⟨u,hu⟩ := surjective B hs nz h t (p - C.mixed q)
  have eq : C.kinetic q u + C.mixed q = p := eq_sub_iff_add_eq.mp hu
  have a := cotangentAdd F.basis s (C.kinetic q u) (C.mixed q)
  rw [eq] at a
  refine ⟨u,?_⟩
  filter_upwards [a,kinetic B hs h u,mixed B hs h] with z b c d
  refine (HarmonicDensity.solve (F.spatial z) nz (vol z) (t z) (HarmonicDensity.representSym _)
    ((F.basis z).symmetric _)).mp ?_
  change TorusDensity.mixed F B z + TorusDensity.kinetic s F B u z = cotangent F.basis s p z
  rw [b,Pi.add_apply]
  exact (add_comm _ _).trans (congrArg₂ (· + ·) c.symm d.symm)
end Gravity.TorusCoefficients

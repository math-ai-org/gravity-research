module
public import Gravity.TorusHamiltonian

/-! Periodic scalar tests and their canonical displacements. The test
directions do not depend on the metric or on its measured coefficients. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusProfiles
open TorusModes TorusParseval TorusFrame TorusGenerator TorusGradient TorusContinuous
open TorusChain TorusDisplacement TorusHamiltonian Filter Set
open ScalarLocalization (Patch)
open TorusWave (Axis)
open scoped ContDiff Topology

abbrev Profile := C(Torus,ℝ)

def translate (f : Profile) (w : Patch) : Profile :=
  ⟨fun z => f (z + TorusShift.displacement w),by fun_prop⟩

def Test (f : Profile) := ContDiffAt ℝ ∞ (translate f) 0

def grad (f : Profile) (z : Torus) (i : Axis) :=
  fderiv ℝ (translate f) 0 (axis i) z

def includeScalar : ℝ →L[ℝ] Components :=
  (LinearMap.single ℝ (fun _ : Fin 11 => ℝ) 10).toContinuousLinearMap

def pureField (f : Profile) : TorusSpacetime.Field :=
  fun _ => includeScalar.compLeftContinuous ℝ Torus f

def lift (s : ℕ) (f : Profile) := TorusSpacetime.state s (pureField f) 0

def displacement (s : ℕ) (p f : Profile) : Phase :=
  WithLp.toLp 2 (lift s f,lower 1 (lift s p))

variable {s : ℕ} (hs : 3 ≤ s) {f p : Profile}

theorem zero (f : Profile) : translate f 0 = f := by
  ext z
  change f (z + TorusShift.displacement 0) = _
  rw [show TorusShift.displacement 0 = 0 from rfl,add_zero]

theorem path (h : Test f) (i : Axis) :
    HasDerivAt (fun r : ℝ => translate f (r • axis i)) (fderiv ℝ (translate f) 0 (axis i)) 0 := by
  have c : HasDerivAt (fun r : ℝ => r • axis i) (axis i) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (axis i)
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 c (by simp)

theorem atPoint (h : Test f) (z : Torus) (i : Axis) :
    HasDerivAt (fun r : ℝ => f (z + TorusShift.displacement (r • axis i))) (grad f z i) 0 := by
  let L : Profile →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ z
  have e := L.hasFDerivAt.comp_hasDerivAt (F := Profile) (E := ℝ) (𝕜 := ℝ) 0 (path h i)
  exact e

theorem smooth (h : Test f) : TorusSpacetime.Smooth univ (pureField f) := by
  intro t _
  have e := (includeScalar.compLeftContinuous ℝ Torus).contDiff.contDiffAt.comp
    (t,(0:Patch)) (h.comp (f := Prod.snd) (t,(0:Patch)) contDiffAt_snd)
  exact e

theorem liftPosition (h : Test f) :
    position hs (lift s f) = includeScalar.compLeftContinuous ℝ Torus f :=
  TorusSpacetime.original hs (smooth h) (mem_univ (0:ℝ))

theorem liftGradient (h : Test f) (z : Torus) (i : Axis) :
    realize hs (gradient i (lift s f)) z = scalar (grad f z i) := by
  let x := lift s f
  have a := (realize hs).hasFDerivAt.comp_hasDerivAt 0
    (TorusGenerator.derivative.mp (TorusBessel.derive i x))
  have b := (includeScalar.compLeftContinuous ℝ Torus).hasFDerivAt.comp_hasDerivAt
    (F := Profile) (E := Fields) (𝕜 := ℝ) 0 (path h i)
  have eq : realize hs ∘ TorusGenerator.path i (lower 1 x) =
      includeScalar.compLeftContinuous ℝ Torus ∘ (fun r : ℝ => translate f (r • axis i)) := by
    funext r
    apply ContinuousMap.ext
    intro y
    rw [Function.comp_apply,TorusGenerator.path,TorusProduct.shiftRealize]
    exact congrArg (fun g : Fields => g (y + TorusShift.displacement (r • axis i)))
      (liftPosition hs h)
  rw [eq] at a
  exact congrArg (fun g : Fields => g z) (a.unique b)

theorem pure (hp : Test p) (hf : Test f) :
    Pure hs (displacement s p f) f p (grad f) where
  position z := congrArg (fun g : Fields => g z) (liftPosition hs hf)
  momentum z := congrArg (fun g : Fields => g z) (liftPosition hs hp)
  space z i := liftGradient hs hf z i

end Gravity.TorusProfiles

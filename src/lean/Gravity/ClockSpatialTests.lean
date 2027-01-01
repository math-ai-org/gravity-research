module
public import Gravity.ClockAxisTranslation
public import Gravity.ClockSourceMode

/-! Smooth Fourier test fields for both phase components. The same
probes are used for local separation and for Euler variations. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSpatial
open TorusModes TorusTranslation TorusGenerator TorusGradient TorusRegularPath
open SpatialEnergy (Op)
open TorusWave (Axis)
open ScalarLocalization (Patch)
open Set Filter Topology
open scoped ContDiff
variable {r s : ℕ} {I : Set ℝ} {t : ℝ}

open TorusSpacetime (shifted)
open TorusParseval (Torus K Component)
open TorusFrame (Components)
open TorusContinuous (Fields realize)
open ClockProbe (probe)
open ClockSource (mode)

def component (i : Axis) (w : Patch) := 48 * w i

theorem axes (w : Patch) :
    component 0 w • axis 0 + (component 1 w • axis 1 + component 2 w • axis 2) = w := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [component,axis] <;> ring

def budget (r : ℕ) := (r+1)+((r+1)+(r+1))

def translate (r : ℕ) (w : Patch) := (rotate w).comp (lower (budget r))

theorem factor (r : ℕ) (w : Patch) :
    translate r w = (along 0 (r+1) (component 0 w)).comp
      ((along 1 (r+1) (component 1 w)).comp (along 2 (r+1) (component 2 w))) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [translate,budget,along,ContinuousLinearMap.comp_apply,← TorusProduct.rotateLower,
    TorusBessel.add,TorusShift.rotateAdd,axes]

theorem regular (r : ℕ) : ContDiff ℝ r (translate r) := by
  have c (i : Axis) : ContDiff ℝ r (fun w => along i (r+1) (component i w)) :=
    (smooth i r).comp (by unfold component; fun_prop)
  simp_rw [show translate r = _ from funext (factor r)]
  exact (c 0).clm_comp ((c 1).clm_comp (c 2))

theorem spatial {y : ℝ → H} (o : IsOpen I)
    (hi : ∀ j, ∃ z : ℝ → H, ContDiffOn ℝ ∞ z I ∧ ∀ t ∈ I, lower j (z t) = y t) :
    TorusRegularPath.Smooth I y := by
  intro t ht
  apply contDiffAt_infty.mpr
  intro r
  obtain ⟨z,c,e⟩ := hi (budget r)
  have l : ContDiffAt ℝ r (fun p : SpaceTime => translate r p.2 (z p.1)) (t,0) :=
    ((regular r).contDiffAt.comp _ contDiffAt_snd).clm_apply
      (((c.contDiffAt (o.mem_nhds ht)).of_le (by simp)).comp _ contDiffAt_fst)
  apply l.congr_of_eventuallyEq
  filter_upwards [(show ContinuousAt Prod.fst (t,(0:Patch)) from continuousAt_fst)
    (o.mem_nhds ht)] with p hp
  rw [orbit,translate,ContinuousLinearMap.comp_apply,e _ hp]

def probeField (k : K) (v : Components) : Fields :=
  ⟨fun z => probe k z • v, by unfold probe; fun_prop⟩

theorem probeSmooth (k : K) (v : Components) :
    TorusSpacetime.Smooth univ (fun _ => probeField k v) := by
  have hi : TorusRegularPath.Smooth univ (fun _ => mode 6 k) := by
    apply spatial isOpen_univ
    intro j
    refine ⟨fun _ => mode (6+j) k,contDiffOn_const,fun _ _ => ?_⟩
    apply TorusBessel.injective 6
    rw [TorusBessel.add,ClockSource.down,ClockSource.down]
  let proj : Components →L[ℝ] Components :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component => ℝ) 0).smulRight v
  let M := (proj.compLeftContinuous ℝ Torus).comp (realize (by decide : 3 ≤ 6))
  have id : shifted (fun _ => probeField k v) = M ∘ orbit (fun _ => mode 6 k) := by
    funext p
    apply ContinuousMap.ext
    intro z
    change probe k (z + TorusShift.displacement p.2) • v =
      realize (by decide : 3 ≤ 6) (rotate p.2 (mode 6 k)) z 0 • v
    rw [TorusProduct.shiftRealize]
    exact congrArg (· • v) ((ClockSource.profile k
      (z + TorusShift.displacement p.2) 0).symm)
  intro t ht
  rw [id]
  exact M.contDiff.contDiffAt.comp _ (hi t ht)

theorem affine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
    HasDerivAt (fun r : ℝ => a + r • b) b 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a

end Gravity.ClockSpatial

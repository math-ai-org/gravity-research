module
public import Gravity.ClockLocalTests

/-! Identify the local coefficient space with the usual smooth scalar
tests, preserving the support and not enlarging the open region. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockStatic
open Filter Set Topology MeasureTheory
open TorusModes TorusParseval TorusProfiles TorusFrame TorusContinuous
open TorusRegularPath (Smooth orbit)
open ScalarLocalization (Patch)
open scoped ContDiff
variable {U : Set Torus} {f : Profile}

def first : ℝ →L[ℝ] Components :=
  (LinearMap.single ℝ (fun _ : Fin 11 => ℝ) 0).toContinuousLinearMap

def field (f : Profile) : TorusSpacetime.Field :=
  fun _ => first.compLeftContinuous ℝ Torus f

theorem smoothField (a : Test f) : TorusSpacetime.Smooth univ (field f) := by
  intro t _
  exact (first.compLeftContinuous ℝ Torus).contDiff.contDiffAt.comp
    (t,(0:Patch)) (a.comp (f := Prod.snd) (t,(0:Patch)) contDiffAt_snd)

def coefficients (f : Profile) :=
  TorusRegularPath.lift 4 (TorusSpacetime.expansion (field f)) 0

theorem recovered (a : Test f) : scalar (coefficients f) = f := by
  have e := TorusRegularPath.recover (TorusSpacetime.expand (smoothField a))
    (mem_univ (0:ℝ)) 4
  have b : realize (by decide : 3 ≤ 4) (coefficients f) = field f 0 := by
    apply TorusContinuous.unique
    filter_upwards [readRealization (by decide : 3 ≤ 4) (coefficients f),
      TorusEncoding.encoded (field f 0)] with z hz hz'
    rw [hz,coefficients,e]
    exact hz'
  ext z
  change realize (by decide : 3 ≤ 4) (coefficients f) z 0 = f z
  rw [b]
  change (Pi.single (0:Fin 11) (f z) : Components) 0 = f z
  simp

theorem represented (a : Test f) (b : tsupport f ⊆ U) :
    coefficients f ∈ localTests U := by
  refine ⟨?_,by rw [recovered a]; exact b⟩
  intro t _
  have l := ((TorusSpacetime.expand (smoothField a)).lifted 4) 0 (mem_univ _)
  have d : ContDiff ℝ ∞ (fun p : ℝ × Patch => ((0:ℝ),p.2)) :=
    contDiff_const.prodMk contDiff_snd
  exact l.comp (t,0) d.contDiffAt

theorem regularTest {u : H} (a : u ∈ localTests U) : Test (scalar u) := by
  have d : ContDiff ℝ ∞ (fun w : Patch => ((0:ℝ),w)) := contDiff_const.prodMk contDiff_id
  have k := (a.1 0 instant.zero).comp (0:Patch) d.contDiffAt
  have e : translate (scalar u) = scalar ∘ (fun w => TorusTranslation.rotate w u) := by
    ext w z
    change realize (by decide : 3 ≤ 4) u (z + TorusShift.displacement w) 0 =
      realize (by decide : 3 ≤ 4) (TorusTranslation.rotate w u) z 0
    rw [TorusProduct.shiftRealize]
  rw [Test,e]
  exact scalar.contDiff.contDiffAt.comp _ k

end Gravity.ClockStatic
